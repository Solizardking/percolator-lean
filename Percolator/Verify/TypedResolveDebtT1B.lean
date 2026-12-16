import Percolator.Verify.TypedResolveDebtT1B0
import Percolator.Verify.TypedResolveDebtT1
import LeanSVM.Verify.Hygiene
/-! Main module `TypedResolveDebtT1B` (Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtT1B
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent TypedResolveFrontedDebt TypedResolveDebtBase
open TypedResolveDebtKernelsA TypedResolveDebtKernels TypedResolveDebtLegOps
open TypedResolveDebtLegKernels TypedResolveDebtDmp TypedResolveDebtT1A TypedResolveDebtT1Clear
open TypedResolveDebtT1 TypedTradeWire1 AbstractMarketSumsT1 AbstractOiLeRawBase AbstractOiLeRawIdK
open AbstractOiLeRawT1 AgaveAuto TxCommitFrame Classical
variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler} {pKeys : List Pubkey} {U : Pubkey → Nat}
open Percolator.Verify.TypedResolveDebtT1B0
export Percolator.Verify.TypedResolveDebtT1B0 (rawBasis_le_sideRaw_of_active clear_rest_debt)
local instance (base other err : Ptr) : SvmPeel.PureOp (Leg.require_market base other err) :=
  ⟨PureM.requireKeyEq _ _ _⟩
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
  obtain ⟨u0, _, _, _, _, cert⟩ := handleClearDeadLeg_core_spec w bounds run
  change Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO
    (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost at run
  unfold Core.TradeAndLiqOps.handleClearDeadLeg at run
  obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp run
  dsimp only at h
  obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi bounds hParse hChk hR1 hR2
  have pf := u.pf
  have hs := u.b.sPreCpi_mem hCpi
  have hCertMem : MemStackOr u.b.sPre sPost
      (TypedKernelInvPfl.PflFoot (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)) :=
    fun x hx => (cert.1 x hx).trans (congrFun hs x)
  have hIdent : DMId u.b.sPre sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) :=
    (dmp_init_id u).trans cert.2.1
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (by decide)
  svm_peel_all h
  bdn slot sC clock
  obtain ⟨clockMem, clockStep⟩ := o13_clock (room.mono (by decide)) clock
  have hMktC : Market.read sC (u.b.dataPtr 1) = Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm clockMem fun _ _ hF => hF.elim
  have hHdrC : PortfolioHeader.read sC (u.b.dataPtr 2) =
      PortfolioHeader.read (u.b.sPreCpi hCpi) (u.b.dataPtr 2) :=
    PortfolioHeader.read_eq_of_memStackOr (pf.vp.mono (by decide)) clockMem fun _ _ hF => hF.elim
  have hLegsC : ∀ j < 8, Leg.read sC (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j)) = legOf u.oP j := by
    intro j hj
    have hJ8 : (UInt64.ofNat j).toNat < 8 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hj
    exact (Leg.read_eq_of_memStackOr (pf.leg hJ8).vl clockMem fun _ _ hF => hF.elim).trans
      (dmp_read_slot_cpi u hj)
  have hSvmC : ∀ mk, svmPflLegs mk sC (u.b.dataPtr 2) = svmPflLegs mk u.b.sPre (u.b.dataPtr 2) := by
    intro mk
    rw [← dmp_svm_cpi (hCpi := hCpi) u mk]
    unfold svmPflLegs
    exact congrArg (List.filter _) (List.map_congr_left fun j hj => by
      have hj8 : j < 8 := List.mem_range.mp hj
      have hJ8 : (UInt64.ofNat j).toNat < 8 := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        exact hj8
      exact Leg.read_eq_of_memStackOr (pf.leg hJ8).vl clockMem fun _ _ hF => hF.elim)
  svm_peel_all h
  bdn idx sF find
  obtain ⟨same, hFirst⟩ := findLegLoop_spec (h := find)
  subst sF
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  have hAct : (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).active ≠ 0 := o10_first hFirst hi
  obtain ⟨_, sRm, hRm, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hEqMk, hEqRm⟩ := (requireKeyEq_ok_iff _ _ _ _ _).mp hRm
  subst sRm
  have hLegMk : (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).market = u.b.key 1 :=
    hEqMk.trans (bundle_key_after_stackOnly 1 (u.hnd 1) clockMem)
  svm_peel_step h
  have hNeFlat : (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).side ≠ SIDE_FLAT := hg.1
  have hRawPos : 0 < (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).rawBasis.toNat :=
    UInt64.lt_iff_toNat_lt.mp hg.2
  bdn sf mid settle
  have sr := o13_room room clockStep (show 56 + 40 ≤ 2048 from by decide)
  obtain ⟨_, stack, _⟩ := o13_settle_cert pf hi sr hAct settle
  obtain ⟨s3, freshMem, freshStep, rest⟩ := o13_fresh_branch pf (input := ACC_MEM_LO)
    (mkt := u.b.slotPtr 1) (pfl := u.b.slotPtr 2) (progId := u.b.progIdPtr)
    (fData := AccountView.dataPtr (u.b.slotPtr 2)) (curSlot := slot)
    (o13_room room (clockStep.trans stack) (by decide)) h
  have hMktF : Market.read s3 (u.b.dataPtr 1) = Market.read mid (u.b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm freshMem fun _ _ hF => hF.elim
  have hLegsF : ∀ j : UInt64, j.toNat < 8 → Leg.read s3 (legPtrAt (u.b.dataPtr 2) j) =
      Leg.read mid (legPtrAt (u.b.dataPtr 2) j) :=
    fun j hj => Leg.read_eq_of_memStackOr (pf.leg hj).vl freshMem fun _ _ hF => hF.elim
  have hSvmF : ∀ mk, svmPflLegs mk s3 (u.b.dataPtr 2) = svmPflLegs mk mid (u.b.dataPtr 2) := by
    intro mk
    unfold svmPflLegs
    exact congrArg (List.filter _) (List.map_congr_left fun j hj => by
      have hj8 : j < 8 := List.mem_range.mp hj
      have hJ8 : (UInt64.ofNat j).toNat < 8 := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        exact hj8
      exact hLegsF (UInt64.ofNat j) hJ8)
  have hMktEqPre : Market.read sC (u.b.dataPtr 1) = mktOf u.oM := by
    rw [hMktC, dmp_mkt_mem hs _, ← u.rdM]
    rfl
  have hHdrEqPre : PortfolioHeader.read sC (u.b.dataPtr 2) = pflOf u.oP := by
    rw [hHdrC, dmp_hdr_mem hs _, ← u.rdP]
    rfl
  have hLegEqPre : Leg.read sC (legPtrAt (u.b.dataPtr 2) idx) = legOf u.oP idx.toNat := by
    have hOf : UInt64.ofNat idx.toNat = idx := UInt64.ofNat_toNat
    simpa only [hOf] using hLegsC idx.toNat hi
  have hFindIdx : findLegIdx u.oP (mktOf u.oM).marketId = some idx.toNat :=
    findLegLoop_eq_findLegIdx (by
      rw [← hMktEqPre]
      exact find) hi hLegsC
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
      rw [hMktC, dmp_mkt_mem hs _, hSvmC]
      exact ok
    obtain ⟨_, hOkMid, hMktPos, hStMid, hLegPos, hSettled, hOthS, hOtherS⟩ :=
      settle_svmPflLegs_step pf hi sr hAct hLegMk hValidSide settle okC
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
      have hJ8 : (UInt64.ofNat j).toNat < 8 := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        exact hj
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
        ((Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1)).status == STATUS_WINDDOWN) s3 = .ok () sPost := by
      rw [hLeg3, hLegPos.2.2.2.1, hLegPos.2.2.2.2]
      exact rest
    have hWd : (Market.read s3 (u.b.dataPtr 1)).status = STATUS_ACTIVE →
        ((Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1)).status == STATUS_WINDDOWN) = false := by
      intro hst
      rw [hMktF] at hst
      have hAct0 : (Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1)).status = STATUS_ACTIVE := by
        rw [← hMktC]
        exact hStMid hst
      rw [hAct0]
      decide
    have hOut := clear_rest_debt (c := c) (w := w) pf hi slot _
      (o13_room room ((clockStep.trans stack).trans freshStep) (by decide))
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

/-- All three T1 DMP ops (`refreshLeg`, `clearDeadLeg`, `claimResolved`) preserve `DebtChainInv`. -/
theorem trade1_preserves_debtChainInv {o : LiveOp}
    (scope : o ∈ [.refreshLeg, .clearDeadLeg, .claimResolved])
    (inv : DebtChainInv w.progId c pKeys U) (bounds : AgaveTxBounds c metas signers ix)
    (run : o.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    let stRec : DebtStepRec :=
      { kind := .live o, pre := c, post := commitTx c metas signers sPost,
        metas := metas, ix := ix }
    DebtChainInv w.progId (commitTx c metas signers sPost) pKeys
      (fun mk => U mk + recUncoveredDebt stRec mk + recSatDebt stRec mk) := by
  cases o
  all_goals simp at scope
  case refreshLeg => exact refreshLeg_preserves_debtChainInv inv bounds run
  case clearDeadLeg => exact clearDeadLeg_preserves_debtChainInv inv bounds run
  case claimResolved =>
    intro stRec
    have hZ : (fun mk => U mk + recUncoveredDebt stRec mk + recSatDebt stRec mk) = U := by
      funext mk
      simp [stRec, recUncoveredDebt, recSatDebt]
    rw [hZ]
    exact claimResolved_preserves_debtChainInv inv bounds run

#print axioms clearDeadLeg_preserves_debtChainInv
#print axioms trade1_preserves_debtChainInv

end Percolator.Verify.TypedResolveDebtT1B

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtT1B."
