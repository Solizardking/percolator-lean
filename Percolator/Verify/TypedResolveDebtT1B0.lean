import Percolator.Verify.TypedResolveDebtT1
import LeanSVM.Verify.Hygiene
/-! Split helper for `TypedResolveDebtT1B` (Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtT1B0
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent TypedResolveFrontedDebt TypedResolveDebtBase
open TypedResolveDebtKernelsA TypedResolveDebtKernels TypedResolveDebtLegOps
open TypedResolveDebtLegKernels TypedResolveDebtDmp TypedResolveDebtT1A TypedResolveDebtT1Clear
open TypedResolveDebtT1 TypedTradeWire1 AbstractMarketSumsT1 AbstractOiLeRawBase AbstractOiLeRawIdK
open AbstractOiLeRawT1 AgaveAuto TxCommitFrame Classical
variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler} {pKeys : List Pubkey} {U : Pubkey → Nat}
local instance (base other err : Ptr) : SvmPeel.PureOp (Leg.require_market base other err) :=
  ⟨PureM.requireKeyEq _ _ _⟩

theorem rawBasis_le_sideRaw_of_active {p i : Ptr} {mk : Pubkey} {ext : List Leg}
    {s : SvmState} {sd : UInt8} (hi : i.toNat < 8)
    (hAct : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (hMk : (Leg.read s (legPtrAt p i)).market = mk)
    (hSide : (Leg.read s (legPtrAt p i)).side = sd) :
    (Leg.read s (legPtrAt p i)).rawBasis.toNat ≤ sideRaw sd (svmPflLegs mk s p ++ ext) := by
  have hOf : UInt64.ofNat i.toNat = i := UInt64.ofNat_toNat
  have hP := (svmPflLegs_perm_split (mk := mk) (s := s) (p := p) hi).append_right ext
  have hOpt : optSlotLeg mk (Leg.read s (legPtrAt p (UInt64.ofNat i.toNat))) =
      [Leg.read s (legPtrAt p i)] := by
    rw [hOf]
    simp [optSlotLeg, hAct, hMk]
  rw [hOpt, List.append_assoc] at hP
  rw [sideRaw_perm hP]
  unfold sideRaw PureChainInvariants.sumBy
  simp only [List.singleton_append, List.filter_cons, hSide, beq_self_eq_true, ↓reduceIte,
    List.map_cons, List.sum_cons]
  omega

theorem clear_rest_debt {d m p i : Ptr} {mk : Pubkey} {ext : List Leg} {u : Nat}
    (pf : PFrame d m p) (hi : i.toNat < 8) {s t : SvmState} (slot : UInt64) (wd : Bool)
    (room : StackRoom s 56)
    (hAct : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (hMk : (Leg.read s (legPtrAt p i)).market = mk)
    (hSide : (Leg.read s (legPtrAt p i)).side = SIDE_LONG ∨ (Leg.read s (legPtrAt p i)).side = SIDE_SHORT)
    (hSet : (Leg.read s (legPtrAt p i)).entryK.toNat =
      TypedChainComposition.kSideOf (Market.read s m) (Leg.read s (legPtrAt p i)).side)
    (hWd : (Market.read s m).status = STATUS_ACTIVE → wd = false)
    (hOk : MktDebtOk (Market.read s m) (svmPflLegs mk s p ++ ext) u)
    (hWf : ∀ j < 8,
      let l := Leg.read s (legPtrAt p (UInt64.ofNat j))
      (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ l.side = SIDE_FLAT) ∧
      (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
      (l.active ≠ 0 → l.market = mk ∨
        ∃ m0, c.accts l.market = some m0 ∧ (IsMktAcct w.progId m0 ∨ IsRetiredAcct w.progId m0)))
    (h : o13Rest m p i slot (Leg.read s (legPtrAt p i)).rawBasis (Leg.read s (legPtrAt p i)).side wd s =
      .ok () t) :
    MktDebtOk (Market.read t m) (svmPflLegs mk t p ++ ext) u ∧
    (∀ j < 8,
      let l := Leg.read t (legPtrAt p (UInt64.ofNat j))
      (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ l.side = SIDE_FLAT) ∧
      (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
      (l.active ≠ 0 → l.market = mk ∨
        ∃ m0, c.accts l.market = some m0 ∧ (IsMktAcct w.progId m0 ∨ IsRetiredAcct w.progId m0))) ∧
    ∀ mk' M', mk' ≠ mk →
      sideRaw SIDE_LONG (svmPflLegs mk' t p) = sideRaw SIDE_LONG (svmPflLegs mk' s p) ∧
      sideRaw SIDE_SHORT (svmPflLegs mk' t p) = sideRaw SIDE_SHORT (svmPflLegs mk' s p) ∧
      unrealLong M' (svmPflLegs mk' t p) = unrealLong M' (svmPflLegs mk' s p) ∧
      unrealShort M' (svmPflLegs mk' t p) = unrealShort M' (svmPflLegs mk' s p) := by
  unfold o13Rest at h
  rcases dmp_ifRun h with ⟨hLong, h⟩ | ⟨hLong, h⟩
  all_goals
    obtain ⟨⟨⟩, mid, close, tail⟩ := (bind_ok_iff ..).mp h
    have run := (by simpa only [hLong, Bool.false_eq_true, ↓reduceIte] using close :
      (if (Leg.read s (legPtrAt p i)).side == SIDE_LONG then
        closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff
          Market.adlLongOff (Leg.read s (legPtrAt p i)).rawBasis wd
      else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff
          Market.adlShortOff (Leg.read s (legPtrAt p i)).rawBasis wd) s = .ok () mid)
    obtain ⟨hOiM, hKL, hKS, hRP, hTP, hIF, hSt, hRN, hRD, hRL, hRS, hWdOi, hLegsM⟩ :=
      closeSingleLegSide_debt pf ((Leg.read s (legPtrAt p i)).side == SIDE_LONG)
        (Leg.read s (legPtrAt p i)).rawBasis wd (room.mono (by decide)) run
        ⟨hOk.2.2.2.2.1, hOk.2.2.2.2.2.1⟩
    have sr := StackStep.room_after room
      (closeSingleLegSide_frame pf ((Leg.read s (legPtrAt p i)).side == SIDE_LONG)
        (Leg.read s (legPtrAt p i)).rawBasis wd (room.mono (by decide)) run).2
    have hSvmM : ∀ mk', svmPflLegs mk' mid p = svmPflLegs mk' s p := by
      intro mk'
      unfold svmPflLegs
      exact congrArg (List.filter _) (List.map_congr_left fun j hj => by
        have hj8 : j < 8 := List.mem_range.mp hj
        have hJ8 : (UInt64.ofNat j).toNat < 8 := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          exact hj8
        exact hLegsM (UInt64.ofNat j) hJ8)
    have hLegI := hLegsM i hi
    have hRawLeL : (Leg.read s (legPtrAt p i)).side = SIDE_LONG →
        (Leg.read s (legPtrAt p i)).rawBasis.toNat ≤ (Market.read s m).rawBasisLong.toNat := fun hs => by
      rw [hOk.2.2.2.2.2.2.1]
      exact rawBasis_le_sideRaw_of_active hi hAct hMk hs
    have hRawLeS : (Leg.read s (legPtrAt p i)).side = SIDE_SHORT →
        (Leg.read s (legPtrAt p i)).rawBasis.toNat ≤ (Market.read s m).rawBasisShort.toNat := fun hs => by
      rw [hOk.2.2.2.2.2.2.2]
      exact rawBasis_le_sideRaw_of_active hi hAct hMk hs
    have hSideCases : ((Leg.read s (legPtrAt p i)).side == SIDE_LONG) = true ∧
          (Leg.read s (legPtrAt p i)).side = SIDE_LONG ∨
        ((Leg.read s (legPtrAt p i)).side == SIDE_LONG) = false ∧
          (Leg.read s (legPtrAt p i)).side = SIDE_SHORT := by
      rcases hSide with hL | hS
      · exact Or.inl ⟨by simp [hL], hL⟩
      · exact Or.inr ⟨by
          rw [hS]
          decide, hS⟩
    have hRawLM : (Market.read mid m).rawBasisLong.toNat +
        (if (Leg.read mid (legPtrAt p i)).side = SIDE_LONG then
          (Leg.read mid (legPtrAt p i)).rawBasis.toNat else 0) =
        sideRaw SIDE_LONG (svmPflLegs mk mid p ++ ext) := by
      rw [hLegI, hSvmM, ← hOk.2.2.2.2.2.2.1, hRL]
      rcases hSideCases with ⟨hb, hL⟩ | ⟨hb, hS⟩
      · rw [hb, hL]
        simp only [↓reduceIte]
        have := hRawLeL hL
        omega
      · have hNe : (Leg.read s (legPtrAt p i)).side ≠ SIDE_LONG := by
          rw [hS]
          decide
        rw [hb]
        simp only [Bool.false_eq_true, ↓reduceIte, hNe, Nat.add_zero]
    have hRawSM : (Market.read mid m).rawBasisShort.toNat +
        (if (Leg.read mid (legPtrAt p i)).side = SIDE_SHORT then
          (Leg.read mid (legPtrAt p i)).rawBasis.toNat else 0) =
        sideRaw SIDE_SHORT (svmPflLegs mk mid p ++ ext) := by
      rw [hLegI, hSvmM, ← hOk.2.2.2.2.2.2.2, hRS]
      rcases hSideCases with ⟨hb, hL⟩ | ⟨hb, hS⟩
      · have hNe : (Leg.read s (legPtrAt p i)).side ≠ SIDE_SHORT := by
          rw [hL]
          decide
        rw [hb]
        simp only [↓reduceIte, hNe, Nat.add_zero]
      · rw [hb, hS]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have := hRawLeS hS
        omega
    have hDebtM : FrontedDebtInv (Market.read mid m) (svmPflLegs mk mid p ++ ext) u := by
      have hD0 := frontedDebtInv_iff.mp hOk.1
      rw [frontedDebtInv_iff]
      unfold debtPotential poolNet unrealLong unrealShort at hD0 ⊢
      rw [hKL, hKS, hRP, hTP, hIF, hSvmM]
      exact hD0
    have hPmM : PotMutex (Market.read mid m) := by
      unfold PotMutex
      rw [hRP, hIF]
      exact hOk.2.1
    have hResM : ResolvedOk (Market.read mid m) := by
      intro hst
      rw [hSt] at hst
      obtain ⟨hNum, hF, hRL0, hRS0⟩ := hOk.2.2.1 hst
      refine ⟨by
          rw [hRN, hRD]
          exact hNum,
        by
          rw [hIF]
          exact hF, ?_, ?_⟩
      · apply UInt64.toNat_inj.mp
        rw [hRL, hRL0]
        split
        all_goals simp
      · apply UInt64.toNat_inj.mp
        rw [hRS, hRS0]
        split
        all_goals simp
    have hActOiM : (Market.read mid m).status = STATUS_ACTIVE →
        (Market.read mid m).oiLong = (Market.read mid m).oiShort := by
      intro hst
      rw [hSt] at hst
      obtain ⟨hOL, hOS⟩ := hWdOi (hWd hst)
      rw [hOL, hOS]
      exact hOk.2.2.2.1 hst
    have hSetM : (Leg.read mid (legPtrAt p i)).entryK.toNat =
        TypedChainComposition.kSideOf (Market.read mid m) (Leg.read mid (legPtrAt p i)).side := by
      rw [hLegI]
      unfold TypedChainComposition.kSideOf at hSet ⊢
      rw [hKL, hKS]
      exact hSet
    have hWfM : ∀ j < 8,
        let l := Leg.read mid (legPtrAt p (UInt64.ofNat j))
        (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ l.side = SIDE_FLAT) ∧
        (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
        (l.active ≠ 0 → l.market = mk ∨
          ∃ m0, c.accts l.market = some m0 ∧ (IsMktAcct w.progId m0 ∨ IsRetiredAcct w.progId m0)) := by
      intro j hj
      have hJ8 : (UInt64.ofNat j).toNat < 8 := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        exact hj
      rw [hLegsM (UInt64.ofNat j) hJ8]
      exact hWf j hj
    have hRes := clear_tail_debt (world := w) (db := c) pf hi slot sr (hLegI ▸ hAct) (hLegI ▸ hMk)
      (hLegI ▸ hSide) hSetM hRawLM hRawSM hOiM hDebtM hPmM hResM hActOiM tail hWfM
    refine ⟨hRes.1, hRes.2.1, fun mk' M' hNe => ?_⟩
    rw [← hSvmM mk']
    exact hRes.2.2 mk' M' hNe

#print axioms clear_rest_debt
end Percolator.Verify.TypedResolveDebtT1B0
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtT1B0."
