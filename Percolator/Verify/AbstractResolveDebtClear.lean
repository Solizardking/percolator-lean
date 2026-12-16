import Percolator.Verify.AbstractExactCoreSpecClearDeadLeg
import Percolator.Verify.AbstractResolveDebtClearRest
import Percolator.Verify.AbstractResolveDebtDmp
import LeanSVM.Verify.Hygiene
/-!
# Op 13 (`clearDeadLeg`) preserves `DebtChainInv` (Issues #158, #171)

Derived from the one-time handler factorization `handleClearDeadLeg_run`, the exact settle spec
(through `AbstractResolveDebtSlot`), and the keystone-based tail accounting `clear_rest_debt`:
no handler or kernel byte-stepping here.
-/
namespace Percolator.Verify.AbstractResolveDebtClear
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt AbstractResolveDebtBase
open AbstractResolveDebtKernels AbstractResolveDebtLegOps AbstractResolveDebtDmp
open AbstractTradeWire1 AbstractExactCoreSpecRefreshLeg AbstractExactCoreSpecClearDeadLeg
open AbstractResolveDebtSlot Classical

variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler} {pKeys : List Pubkey} {U : Pubkey → Nat}

/-- Op 13 (`clearDeadLeg`) preserves `DebtChainInv` with exact deterministic uncovered & sat debt. -/
theorem clearDeadLeg_preserves_debtChainInv (inv : DebtChainInv w.progId c pKeys U)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : LiveOp.clearDeadLeg.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    let stRec : DebtStepRec :=
      { kind := .live .clearDeadLeg, pre := c, post := commitTx c metas signers sPost,
        metas := metas, ix := ix }
    DebtChainInv w.progId (commitTx c metas signers sPost) pKeys
      (fun mk => U mk + recUncoveredDebt stRec mk + recSatDebt stRec mk) := by
  intro stRec
  obtain ⟨u, idx, slot, sC, r⟩ := handleClearDeadLeg_run w bounds run
  have pf := u.pf
  have hi := r.hi
  have hs := u.b.sPreCpi_mem hCpi
  have hAct := r.active
  have hLegMk := r.market
  have hNeFlat := r.side
  have hRawPos := r.raw
  obtain ⟨-, hMktC, hHdrC, hLegC, hLegsC⟩ := pre_reads u r.stack
  obtain ⟨sf, mid, s3, settle, freshMem, room3, rest⟩ := r.body
  have hCertMem : MemStackOr u.b.sPre sPost
      (AbstractKernelInvPfl.PflFoot (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)) :=
    fun x hx => (r.cert.1 x hx).trans (congrFun hs x)
  have hIdent : DMId u.b.sPre sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) :=
    (dmp_init_id u).trans r.cert.2.1
  have hSvmC : ∀ mk, svmPflLegs mk sC (u.b.dataPtr 2) = svmPflLegs mk u.b.sPre (u.b.dataPtr 2) := fun mk => by
    unfold svmPflLegs
    exact congrArg (List.filter _) (List.map_congr_left fun j hj => hLegC _ (Specs.ofNat_lt8 (List.mem_range.mp hj)))
  have hMktF : Market.read s3 (u.b.dataPtr 1) = Market.read mid (u.b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm freshMem fun _ _ hF => hF.elim
  have hLegsF : ∀ j : UInt64, j.toNat < 8 → Leg.read s3 (legPtrAt (u.b.dataPtr 2) j) =
      Leg.read mid (legPtrAt (u.b.dataPtr 2) j) :=
    fun j hj => Leg.read_eq_of_memStackOr (pf.leg hj).vl freshMem fun _ _ hF => hF.elim
  have hSvmF : ∀ mk, svmPflLegs mk s3 (u.b.dataPtr 2) = svmPflLegs mk mid (u.b.dataPtr 2) := fun mk => by
    unfold svmPflLegs
    exact congrArg (List.filter _) (List.map_congr_left fun j hj => hLegsF _ (Specs.ofNat_lt8 (List.mem_range.mp hj)))
  have hMktEqPre : Market.read sC (u.b.dataPtr 1) = mktOf u.oM := hMktC.trans u.rdM.symm
  have hHdrEqPre : PortfolioHeader.read sC (u.b.dataPtr 2) = pflOf u.oP := hHdrC.trans u.rdP.symm
  have hLegEqPre : Leg.read sC (legPtrAt (u.b.dataPtr 2) idx) = legOf u.oP idx.toNat := by
    simpa only [UInt64.ofNat_toNat] using hLegsC idx.toNat hi
  have hFindIdx : findLegIdx u.oP (mktOf u.oM).marketId = some idx.toNat :=
    findLegLoop_eq_findLegIdx (hMktEqPre ▸ r.find) hi hLegsC
  let uD := legUncoveredDebt (Market.read sC (u.b.dataPtr 1)) (PortfolioHeader.read sC (u.b.dataPtr 2))
    (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx))
  let sD := refreshSatExcess (Market.read sC (u.b.dataPtr 1)) (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx))
  have hRecEq : ∀ mk, recUncoveredDebt stRec mk + recSatDebt stRec mk =
      if mk = u.b.key 1 then uD + sD else 0 := by
    intro mk
    unfold recUncoveredDebt recSatDebt
    dsimp only [stRec]
    have hM1 : metaKeyAt metas 1 = some (u.b.key 1) := metaKeyAt_bundle u.b 1
    have hM2 : metaKeyAt metas 2 = some (u.b.key 2) := metaKeyAt_bundle u.b 2
    rw [hM1, hM2]
    by_cases hEq : mk = u.b.key 1
    · rw [hEq]
      simp only [beq_self_eq_true, ↓reduceIte]
      dsimp only [acctPairDebt]
      rw [u.hM, u.hP]
      dsimp only [slotUncoveredDebt, slotSatExcess]
      rw [hFindIdx]
      dsimp only [uD, sD]
      rw [← hLegEqPre, hLegMk]
      simp only [beq_self_eq_true, ↓reduceIte, hMktEqPre, hHdrEqPre]
    · have hF : (some (u.b.key 1) == some mk) = false := beq_false_of_ne (fun e => hEq (Option.some.inj e).symm)
      simp [hEq, hF]
  have hUeq : (fun mk => U mk + recUncoveredDebt stRec mk + recSatDebt stRec mk) =
      (fun mk => if mk = u.b.key 1 then U mk + (uD + sD) else U mk) := by
    funext mk
    have h1 := hRecEq mk
    by_cases hEq : mk = u.b.key 1
    · simp only [hEq, ↓reduceIte] at h1 ⊢
      omega
    · simp only [hEq, ↓reduceIte] at h1 ⊢
      omega
  rw [hUeq]
  have hValidSide : (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).side = SIDE_LONG ∨
      (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).side = SIDE_SHORT ∨
      (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).side = SIDE_FLAT := by
    rw [hLegEqPre]
    exact (inv.2.2.1 (u.b.key 2) u.oP u.hP ⟨u.ownP, u.szP, u.magP⟩ idx.toNat hi).1
  have hSideLS : (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).side = SIDE_LONG ∨
      (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).side = SIDE_SHORT :=
    hValidSide.elim Or.inl fun h2 => h2.elim Or.inr fun hF => absurd hF hNeFlat
  have hCore : ∀ ext (ok : MktDebtOk (Market.read u.b.sPre (u.b.dataPtr 1))
      (svmPflLegs (u.b.key 1) u.b.sPre (u.b.dataPtr 2) ++ ext) (U (u.b.key 1))),
      MktDebtOk (Market.read sPost (u.b.dataPtr 1))
        (svmPflLegs (u.b.key 1) sPost (u.b.dataPtr 2) ++ ext) (U (u.b.key 1) + (uD + sD)) ∧
      (∀ j < 8,
        let l := Leg.read sPost (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j))
        (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ l.side = SIDE_FLAT) ∧
        (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
        (l.active ≠ 0 → l.market = u.b.key 1 ∨
          ∃ m0, c.accts l.market = some m0 ∧ (IsMktAcct w.progId m0 ∨ IsRetiredAcct w.progId m0))) ∧
      ∀ mk' M', mk' ≠ u.b.key 1 →
        sideRaw SIDE_LONG (svmPflLegs mk' sPost (u.b.dataPtr 2)) =
          sideRaw SIDE_LONG (svmPflLegs mk' u.b.sPre (u.b.dataPtr 2)) ∧
        sideRaw SIDE_SHORT (svmPflLegs mk' sPost (u.b.dataPtr 2)) =
          sideRaw SIDE_SHORT (svmPflLegs mk' u.b.sPre (u.b.dataPtr 2)) ∧
        unrealLong M' (svmPflLegs mk' sPost (u.b.dataPtr 2)) =
          unrealLong M' (svmPflLegs mk' u.b.sPre (u.b.dataPtr 2)) ∧
        unrealShort M' (svmPflLegs mk' sPost (u.b.dataPtr 2)) =
          unrealShort M' (svmPflLegs mk' u.b.sPre (u.b.dataPtr 2)) := by
    intro ext ok
    have okC : MktDebtOk (Market.read sC (u.b.dataPtr 1))
        (svmPflLegs (u.b.key 1) sC (u.b.dataPtr 2) ++ ext) (U (u.b.key 1)) := by
      rw [hMktC, hSvmC]
      exact ok
    obtain ⟨_, hOkMid, hMktPos, hStMid, hLegPos, hSettled, hOthS, hOtherS⟩ :=
      AbstractResolveDebtSlot.settle_svmPflLegs_step pf hi (r.room.mono (by decide)) hAct hLegMk hValidSide
        settle okC
    simp only [↓reduceIte] at hOkMid
    have hLeg3 : Leg.read s3 (legPtrAt (u.b.dataPtr 2) idx) =
        Leg.read mid (legPtrAt (u.b.dataPtr 2) idx) := hLegsF idx hi
    have hWf3 : ∀ j < 8,
        let l := Leg.read s3 (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j))
        (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ l.side = SIDE_FLAT) ∧
        (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
        (l.active ≠ 0 → l.market = u.b.key 1 ∨
          ∃ m0, c.accts l.market = some m0 ∧ (IsMktAcct w.progId m0 ∨ IsRetiredAcct w.progId m0)) := by
      intro j hj
      have hJ8 := Specs.ofNat_lt8 hj
      dsimp only
      rw [hLegsF (UInt64.ofNat j) hJ8]
      by_cases hji : UInt64.ofNat j = idx
      · rw [hji, hLegPos.1, hLegPos.2.1, hLegPos.2.2.2.1, hLegPos.2.2.2.2, hLegEqPre]
        have hW := inv.2.2.1 (u.b.key 2) u.oP u.hP ⟨u.ownP, u.szP, u.magP⟩ idx.toNat hi
        exact ⟨hW.1, hW.2.1, fun ha => Or.inr (hW.2.2 ha)⟩
      · rw [hOthS (UInt64.ofNat j) hJ8 hji, hLegsC j hj]
        have hW := inv.2.2.1 (u.b.key 2) u.oP u.hP ⟨u.ownP, u.szP, u.magP⟩ j hj
        exact ⟨hW.1, hW.2.1, fun ha => Or.inr (hW.2.2 ha)⟩
    have hOk3 : MktDebtOk (Market.read s3 (u.b.dataPtr 1))
        (svmPflLegs (u.b.key 1) s3 (u.b.dataPtr 2) ++ ext) (U (u.b.key 1) + (uD + sD)) := by
      rw [hMktF, hSvmF, ← Nat.add_assoc]
      exact hOkMid
    have hRestEq : o13Rest (u.b.dataPtr 1) (u.b.dataPtr 2) idx slot
        (Leg.read s3 (legPtrAt (u.b.dataPtr 2) idx)).rawBasis
        (Leg.read s3 (legPtrAt (u.b.dataPtr 2) idx)).side
        ((Market.read sC (u.b.dataPtr 1)).status == STATUS_WINDDOWN) s3 = .ok () sPost := by
      rw [hLeg3, hLegPos.2.2.2.1, hLegPos.2.2.2.2]
      exact rest
    have hWd : (Market.read s3 (u.b.dataPtr 1)).status = STATUS_ACTIVE →
        ((Market.read sC (u.b.dataPtr 1)).status == STATUS_WINDDOWN) = false := by
      intro hst
      rw [hMktF] at hst
      rw [hStMid hst]
      decide
    have hOut := AbstractResolveDebtClearRest.clear_rest_debt (c := c) (w := w) pf hi slot _ room3
      (by
        rw [hLeg3, hLegPos.1]
        exact hAct)
      (by
        rw [hLeg3, hLegPos.2.1]
        exact hLegMk)
      (by
        rw [hLeg3, hLegPos.2.2.2.1]
        exact hSideLS)
      (by
        rw [hLeg3, hMktF]
        exact hSettled (by
          rw [hLegPos.2.2.2.1]
          exact hNeFlat) (by
          rw [hLegPos.2.2.2.2]
          exact hRawPos))
      hWd hOk3 hWf3 hRestEq
    refine ⟨hOut.1, hOut.2.1, fun mk' M' hNe => ?_⟩
    rw [← hSvmC mk', ← hOtherS mk' hNe, ← hSvmF mk']
    exact hOut.2.2 mk' M' hNe
  have okPre := mktDebtOk_perm (progMarketLegs_perm_split1 (mk := u.b.key 1) inv.1
    (inv.2.1 (u.b.key 2) u.oP u.hP ⟨u.ownP, u.szP, u.magP⟩) u.hP ⟨u.ownP, u.szP, u.magP⟩)
    (inv.2.2.2 (u.b.key 1) u.oM u.hM ⟨u.ownM, u.szM, u.magM⟩)
  change MktDebtOk (Market.readBytes u.oM.data) _ _ at okPre
  rw [u.rdM, ← svmPflLegs_eq_pflLegsFor (leg_pre_read u)] at okPre
  exact dmp_debtChainInv (dU := uD + sD) u inv hCertMem hIdent
    (hCore _ okPre).2.1 (hCore _ okPre).2.2 (fun ext ok => (hCore ext ok).1)

end Percolator.Verify.AbstractResolveDebtClear

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtClear."
