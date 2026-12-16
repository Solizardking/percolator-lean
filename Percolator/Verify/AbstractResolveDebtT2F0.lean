import Percolator.Verify.AbstractResolveDebtKernels
import Percolator.Verify.AbstractExactCoreSpecRefreshLeg
import Percolator.Verify.AbstractResolveDebtT2E
import LeanSVM.Verify.Hygiene
/-! Split helper for `AbstractResolveDebtLiqFinish1` (Issue #158). -/
namespace Percolator.Verify.AbstractResolveDebtT2F0
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt
open AbstractTradeWire1 AbstractTradeWire2 TypedLiqPhases AbstractLiqMode1Base TypedLiqId TypedLiqEnv4
open AbstractKernelInvPfl AbstractMarketSumsTransport AbstractMarketSumsT1 AbstractMarketSumsT2
open AgaveAuto TxCommitFrame
open AbstractResolveDebtBase AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame
open AbstractResolveDebtKernels AbstractResolveDebtLegOps
open AbstractResolveDebtLegRaw AbstractResolveDebtDmp AbstractResolveDebtClaim AbstractResolveDebtDust
open AbstractResolveDebtSlot AbstractExactCoreSpecRefreshLeg
open AbstractResolveDebtT2FeeA
open AbstractResolveDebtT2C AbstractResolveDebtT2D AbstractResolveDebtT2E
theorem liqRawClose_bounds (sf cap lock req rawB : UInt64) (hPos : 0 < rawB.toNat) :
    0 < (liqRawClose sf cap lock req rawB).toNat ∧
    (liqRawClose sf cap lock req rawB).toNat ≤ rawB.toNat := by
  unfold liqRawClose
  split
  · exact ⟨hPos, Nat.le_refl _⟩
  · rename_i hN
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hN
    have hNe0 : req ≠ 0 := hN.1.2
    have hLt : req < rawB := by
      have hNge : ¬ rawB ≤ req := hN.2
      exact UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_ge fun hge => hNge (UInt64.le_iff_toNat_le.mpr hge))
    have hPosR : 0 < req.toNat := by
      have h0 : req.toNat ≠ 0 := fun h => hNe0 (UInt64.toNat_inj.mp h)
      omega
    exact ⟨hPosR, Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hLt)⟩

theorem svm_eq_of_legPos {mk : Pubkey} {p : Ptr} {s1 s2 : SvmState} {M : Market}
    (h : ∀ j : UInt64, j.toNat < 8 →
      LegPosFieldsEq (Leg.read s1 (legPtrAt p j)) (Leg.read s2 (legPtrAt p j)) ∧
      (Leg.read s2 (legPtrAt p j)).entryK = (Leg.read s1 (legPtrAt p j)).entryK) :
    sideRaw SIDE_LONG (svmPflLegs mk s2 p) = sideRaw SIDE_LONG (svmPflLegs mk s1 p) ∧
    sideRaw SIDE_SHORT (svmPflLegs mk s2 p) = sideRaw SIDE_SHORT (svmPflLegs mk s1 p) ∧
    unrealLong M (svmPflLegs mk s2 p) = unrealLong M (svmPflLegs mk s1 p) ∧
    unrealShort M (svmPflLegs mk s2 p) = unrealShort M (svmPflLegs mk s1 p) := by
  have hL (j : Nat) (hj : j < 8) :=
    h (UInt64.ofNat j) (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hj)
  have hFilt (sd : UInt8) :
      ((svmPflLegs mk s2 p).filter fun l => l.side == sd).map (fun l => l.rawBasis.toNat) =
      ((svmPflLegs mk s1 p).filter fun l => l.side == sd).map (fun l => l.rawBasis.toNat) := by
    unfold svmPflLegs
    have hStep (ks : List Nat) (hks : ∀ j ∈ ks, j < 8) :
        (((ks.map fun j => Leg.read s2 (legPtrAt p (UInt64.ofNat j))).filter
          fun l => l.active != 0 && l.market == mk).filter fun l => l.side == sd).map
            (fun l => l.rawBasis.toNat) =
        (((ks.map fun j => Leg.read s1 (legPtrAt p (UInt64.ofNat j))).filter
          fun l => l.active != 0 && l.market == mk).filter fun l => l.side == sd).map
            (fun l => l.rawBasis.toNat) := by
      induction ks with
      | nil => rfl
      | cons j rest ih =>
        have hj := hL j (hks j List.mem_cons_self)
        simp only [List.map_cons, List.filter_cons, hj.1.1, hj.1.2.1]
        split
        · simp only [List.filter_cons, hj.1.2.2.2.1]
          split
          · simp only [List.map_cons, hj.1.2.2.2.2]
            exact congrArg _ (ih fun q hq => hks q (List.mem_cons_of_mem j hq))
          · exact ih fun q hq => hks q (List.mem_cons_of_mem j hq)
        · exact ih fun q hq => hks q (List.mem_cons_of_mem j hq)
    exact hStep (List.range MAX_LEGS.toNat) fun _ hj => List.mem_range.mp hj
  have hUn (sd : UInt8) (k : Nat) :
      ((svmPflLegs mk s2 p).filter fun l => l.side == sd).map (legUnreal k) =
      ((svmPflLegs mk s1 p).filter fun l => l.side == sd).map (legUnreal k) := by
    unfold svmPflLegs
    have hStep (ks : List Nat) (hks : ∀ j ∈ ks, j < 8) :
        (((ks.map fun j => Leg.read s2 (legPtrAt p (UInt64.ofNat j))).filter
          fun l => l.active != 0 && l.market == mk).filter fun l => l.side == sd).map (legUnreal k) =
        (((ks.map fun j => Leg.read s1 (legPtrAt p (UInt64.ofNat j))).filter
          fun l => l.active != 0 && l.market == mk).filter fun l => l.side == sd).map (legUnreal k) := by
      induction ks with
      | nil => rfl
      | cons j rest ih =>
        have hj := hL j (hks j List.mem_cons_self)
        simp only [List.map_cons, List.filter_cons, hj.1.1, hj.1.2.1]
        split
        · simp only [List.filter_cons, hj.1.2.2.2.1]
          split
          · simp only [List.map_cons, legUnreal, hj.1.2.2.2.2, hj.2]
            exact congrArg _ (ih fun q hq => hks q (List.mem_cons_of_mem j hq))
          · exact ih fun q hq => hks q (List.mem_cons_of_mem j hq)
        · exact ih fun q hq => hks q (List.mem_cons_of_mem j hq)
    exact hStep (List.range MAX_LEGS.toNat) fun _ hj => List.mem_range.mp hj
  exact ⟨congrArg List.sum (hFilt SIDE_LONG), congrArg List.sum (hFilt SIDE_SHORT),
    congrArg List.sum (hUn SIDE_LONG M.kLong.toNat), congrArg List.sum (hUn SIDE_SHORT M.kShort.toNat)⟩

theorem kSide_eq_of_toNat {M : Market} {L : Leg} {sd : UInt8}
    (hSd : sd = SIDE_LONG ∨ sd = SIDE_SHORT)
    (h : L.entryK.toNat = TypedChainComposition.kSideOf M sd) :
    L.entryK = Percolator.Core.Kernels.Specs.kSideOf M sd := by
  apply UInt64.toNat_inj.mp
  rw [h]
  rcases hSd with rfl | rfl
  · simp [TypedChainComposition.kSideOf, Percolator.Core.Kernels.Specs.kSideOf]
  · simp [TypedChainComposition.kSideOf, Percolator.Core.Kernels.Specs.kSideOf,
      show (SIDE_SHORT == SIDE_LONG) = false by decide]

theorem key7_of_agree6 {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas signers ix pid 7) (b8 : TxSlotBundle c metas signers ix pid 8)
    (hNd7 : b8.nonDup 7 = true) {sF : SvmState}
    (hAg : ∀ x : Ptr, (b.slotPtr 6).toNat ≤ x.toNat → sF.mem x = (b.sPreCpi hCpi).mem x) :
    readPubkey sF (AccountView.keyPtr (b8.slotPtr 7)) = b8.key 7 := by
  have hS : b.sPreCpi hCpi = b8.sPreCpi hCpi := rfl
  have hSp : b.specs = b8.specs := rfl
  have hP6 : b.slotPtr 6 = b8.slotPtr 6 := congrArg (accPtr ACC_MEM_LO · 6) hSp
  rw [hS, hP6] at hAg
  have hge : (b8.slotPtr 6).toNat ≤ (b8.slotPtr 7).toNat :=
    slotPtr_mono b8 (by decide : 6 ≤ 7) (Nat.lt_of_lt_of_le (by decide) b8.hLen)
  have hSub : FrameAuto.WithinSlot b8 7 (AccountView.keyPtr (b8.slotPtr 7)) 32 :=
    FrameAuto.slot_subspan (b := b8) (i := 7) (off := 8) (w := 32) hNd7 (by
      change 40 ≤ 88 + (b8.acct 7).data.size + ABI.maxPermittedDataIncrease.toNat
      svm_wire_arith)
  have hNW : (AccountView.keyPtr (b8.slotPtr 7)).toNat + 32 ≤ 2 ^ 64 :=
    Nat.le_of_lt (b8.keyPtr_spanValid hNd7).2
  have hAgree : ∀ x, inSpan (AccountView.keyPtr (b8.slotPtr 7)) 32 x →
      sF.mem x = b8.sPre.mem x := fun x hx =>
    (hAg x (Nat.le_trans hge (Nat.le_trans hSub.1 hx.1))).trans (congrFun (b8.sPreCpi_mem hCpi) x)
  have h1 := AbstractTradeWire1.rdPk_eq hNW hAgree
  have h2 := b8.lift_read_keyPtr (i := ⟨7, by decide⟩) hNd7
  exact h1.trans h2

#print axioms svm_eq_of_legPos
#print axioms key7_of_agree6
end Percolator.Verify.AbstractResolveDebtT2F0
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtT2F0."
