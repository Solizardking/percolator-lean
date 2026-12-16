import Percolator.Verify.TypedResolveDebtT1A0
import Percolator.Verify.TypedResolveDebtDmp
import LeanSVM.Verify.Hygiene
/-! Main module `TypedResolveDebtT1A` (Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtT1A
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent TypedResolveFrontedDebt TypedResolveDebtBase
open TypedResolveDebtKernelsA TypedResolveDebtKernels TypedResolveDebtLegOps
open TypedResolveDebtLegKernels TypedResolveDebtDmp TypedTradeWire1 AbstractMarketSumsT1
open AbstractOiLeRawBase AbstractOiLeRawIdK AgaveAuto TxCommitFrame Classical
open Percolator.Verify.TypedResolveDebtT1A0
export Percolator.Verify.TypedResolveDebtT1A0 (dmp_leg_mem claim_step_all)
local instance (base other err : Ptr) : SvmPeel.PureOp (Leg.require_market base other err) :=
  ⟨PureM.requireKeyEq _ _ _⟩
variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler} {pKeys : List Pubkey} {U : Pubkey → Nat}
private theorem claim_finish {world : TypedWorld} {db : AccountDb} {d m p idx : Ptr} {mk : Pubkey}
    {ext : List Leg} {u : Nat} (pf : PFrame d m p) (hi : idx.toNat < 8) {s1 t : SvmState}
    {pay pp : UInt64} (hPayLe : pay.toNat ≤ pp.toNat)
    (hSt : (Market.read s1 m).status = STATUS_RESOLVED)
    (hFr0 : (Market.read s1 m).insFronted = 0)
    (hWf1 : ∀ j < 8,
      let l := Leg.read s1 (legPtrAt p (UInt64.ofNat j))
      (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ l.side = SIDE_FLAT) ∧
      (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
      (l.active ≠ 0 → l.market = mk ∨
        ∃ m0, db.accts l.market = some m0 ∧ (IsMktAcct world.progId m0 ∨ IsRetiredAcct world.progId m0)))
    (ok1 : MktDebtOk (Market.read s1 m) (svmPflLegs mk s1 p ++ ext) u)
    (h : (do
      if pay > 0 then
        let _ ← Market.sub_realizedPool m pay
        let _ ← Dex.sub_totalResidual d pay
        let _ ← PortfolioHeader.add_capital p pay
        let _ ← Dex.add_totalCapital d pay
      if pp > 0 then
        let _ ← Market.sub_totalPosPnl m pp
      Leg.set_posPnl (legPtrAt p idx) 0
      freeLegIfEmpty p idx
      sweepResolvedDust d m : SolanaM Unit) s1 = .ok () t) :
    MktDebtOk (Market.read t m) (svmPflLegs mk t p ++ ext) u ∧
    (∀ j < 8,
      let l := Leg.read t (legPtrAt p (UInt64.ofNat j))
      (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ l.side = SIDE_FLAT) ∧
      (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
      (l.active ≠ 0 → l.market = mk ∨
        ∃ m0, db.accts l.market = some m0 ∧ (IsMktAcct world.progId m0 ∨ IsRetiredAcct world.progId m0))) ∧
    ∀ mk' M', mk' ≠ mk →
      sideRaw SIDE_LONG (svmPflLegs mk' t p) = sideRaw SIDE_LONG (svmPflLegs mk' s1 p) ∧
      sideRaw SIDE_SHORT (svmPflLegs mk' t p) = sideRaw SIDE_SHORT (svmPflLegs mk' s1 p) ∧
      unrealLong M' (svmPflLegs mk' t p) = unrealLong M' (svmPflLegs mk' s1 p) ∧
      unrealShort M' (svmPflLegs mk' t p) = unrealShort M' (svmPflLegs mk' s1 p) := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s1 s1 d m p (legPtrAt p idx) _ _ _ _)
  repeat' (first | ctx_peel_step h | unlet_run h | split at h)
  all_goals
    apply claim_step_all (w := world) (c := db) pf hi c hSt ?_ ⟨LegPosFieldsEq.refl _, rfl⟩ h hWf1 ok1
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hSt, rfl, rfl, hFr0, ?_⟩
    unfold poolNet
    simp only [hFr0, UInt64.toNat_zero]
    try rw [u64_sub_toNat (by assumption)]
    try rw [u64_sub_toNat (by assumption)]
    simp only [GT.gt, UInt64.lt_iff_toNat_lt, UInt64.toNat_zero] at *
    omega

/-- `claimResolved` (Op 17) preserves `DebtChainInv` with zero debt. -/
theorem claimResolved_preserves_debtChainInv (inv : DebtChainInv w.progId c pKeys U)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : LiveOp.claimResolved.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    DebtChainInv w.progId (commitTx c metas signers sPost) pKeys U := by
  obtain ⟨u, cert⟩ := handleClaimResolved_cert w bounds run
  have hs := u.b.sPreCpi_mem hCpi
  have hInit : DMId u.b.sPre (u.b.sPreCpi hCpi) (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) :=
    ⟨congrArg Dex.magic (dmp_dex_mem hs _), congrArg Market.magic (dmp_mkt_mem hs _),
      congrArg Market.dex (dmp_mkt_mem hs _), congrArg PortfolioHeader.magic (dmp_hdr_mem hs _),
      congrArg PortfolioHeader.dex (dmp_hdr_mem hs _)⟩
  have hLegPre : ∀ j < 8, Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j)) = legOf u.oP j := by
    intro j hj
    have oldP := dmp_acct_eq u.b u.hP
    have hSzLe : portfolioLayout.totalSize.toNat ≤ (u.b.acct 2).data.size := by
      rw [oldP, u.szP]
      exact Nat.le_refl _
    have hR := (portfolioLayout.readBytes_pre u.b (u.hnd 2) hSzLe).2.1 j hj
    rw [oldP] at hR
    exact hR.symm
  have hPflPre : IsPflAcct w.progId u.oP := ⟨u.ownP, u.szP, u.magP⟩
  have hWfS : ∀ j < 8,
      let l := Leg.read (u.b.sPreCpi hCpi) (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j))
      (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ l.side = SIDE_FLAT) ∧
      (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
      (l.active ≠ 0 → l.market = u.b.key 1 ∨
        ∃ m0, c.accts l.market = some m0 ∧ (IsMktAcct w.progId m0 ∨ IsRetiredAcct w.progId m0)) := by
    intro j hj
    have hEq := (dmp_leg_mem hs (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j))).trans (hLegPre j hj)
    dsimp only
    rw [hEq]
    have hwf := inv.2.2.1 (u.b.key 2) u.oP u.hP hPflPre j hj
    exact ⟨hwf.1, hwf.2.1, fun hact => Or.inr (hwf.2.2 hact)⟩
  have hSvmPre : ∀ mk, svmPflLegs mk (u.b.sPreCpi hCpi) (u.b.dataPtr 2) =
      svmPflLegs mk u.b.sPre (u.b.dataPtr 2) := fun mk => by
    unfold svmPflLegs
    exact congrArg (List.filter _) (List.map_congr_left fun j _ =>
      dmp_leg_mem hs (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j)))
  have hBody : ∀ ext,
      MktDebtOk (Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1))
        (svmPflLegs (u.b.key 1) (u.b.sPreCpi hCpi) (u.b.dataPtr 2) ++ ext) (U (u.b.key 1)) →
      MktDebtOk (Market.read sPost (u.b.dataPtr 1))
        (svmPflLegs (u.b.key 1) sPost (u.b.dataPtr 2) ++ ext) (U (u.b.key 1)) ∧
      (∀ j < 8,
        let l := Leg.read sPost (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j))
        (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ l.side = SIDE_FLAT) ∧
        (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
        (l.active ≠ 0 → l.market = u.b.key 1 ∨
          ∃ m0, c.accts l.market = some m0 ∧ (IsMktAcct w.progId m0 ∨ IsRetiredAcct w.progId m0))) ∧
      ∀ mk' M', mk' ≠ u.b.key 1 →
        sideRaw SIDE_LONG (svmPflLegs mk' sPost (u.b.dataPtr 2)) =
          sideRaw SIDE_LONG (svmPflLegs mk' (u.b.sPreCpi hCpi) (u.b.dataPtr 2)) ∧
        sideRaw SIDE_SHORT (svmPflLegs mk' sPost (u.b.dataPtr 2)) =
          sideRaw SIDE_SHORT (svmPflLegs mk' (u.b.sPreCpi hCpi) (u.b.dataPtr 2)) ∧
        unrealLong M' (svmPflLegs mk' sPost (u.b.dataPtr 2)) =
          unrealLong M' (svmPflLegs mk' (u.b.sPreCpi hCpi) (u.b.dataPtr 2)) ∧
        unrealShort M' (svmPflLegs mk' sPost (u.b.dataPtr 2)) =
          unrealShort M' (svmPflLegs mk' (u.b.sPreCpi hCpi) (u.b.dataPtr 2)) := by
    intro ext ok
    change Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost at run
    unfold Core.TradeAndLiqOps.handleClaimResolved at run
    obtain ⟨⟨_, _, _, _, _⟩, _, hParse, h⟩ := (bind_ok_iff ..).mp run
    dsimp only at h
    obtain ⟨_, _, hChk, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, _, hR1, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, _, hR2, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨u', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi bounds hParse hChk hR1 hR2
    have hSameData : u'.b.dataPtr 0 = u.b.dataPtr 0 ∧ u'.b.dataPtr 1 = u.b.dataPtr 1 ∧
        u'.b.dataPtr 2 = u.b.dataPtr 2 := ⟨rfl, rfl, rfl⟩
    let d := u'.b.dataPtr 0
    let m := u'.b.dataPtr 1
    let p := u'.b.dataPtr 2
    generalize hs0 : serializeTxWithCpi c metas signers ix w.progId hCpi = s0 at h
    svm_peel_all h
    obtain ⟨idx, sF, find, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨same, _⟩ := TypedKernelInvPfl.findLegLoop_pure _ _ _ _ _ _ _ rfl find
    subst sF
    svm_peel_step h
    have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
    svm_peel_all h
    subst hs0
    have hSt : (Market.read (u.b.sPreCpi hCpi) m).status = STATUS_RESOLVED := by assumption
    obtain ⟨hNumLe, hFr0, _, _⟩ := ok.2.2.1 hSt
    have finish (pay pp : UInt64) (s1 : SvmState) (hPayLe : pay.toNat ≤ pp.toNat)
        (hMktEq : Market.read s1 m = Market.read (u.b.sPreCpi hCpi) m)
        (hLegEq : ∀ j : UInt64, j.toNat < 8 →
          Leg.read s1 (legPtrAt p j) = Leg.read (u.b.sPreCpi hCpi) (legPtrAt p j))
        (hRun : (do
          if pay > 0 then
            let _ ← Market.sub_realizedPool m pay
            let _ ← Dex.sub_totalResidual d pay
            let _ ← PortfolioHeader.add_capital p pay
            let _ ← Dex.add_totalCapital d pay
          if pp > 0 then
            let _ ← Market.sub_totalPosPnl m pp
          Leg.set_posPnl (legPtrAt p idx) 0
          freeLegIfEmpty p idx
          sweepResolvedDust d m : SolanaM Unit) s1 = .ok () sPost) :
        MktDebtOk (Market.read sPost m)
          (svmPflLegs (u.b.key 1) sPost p ++ ext) (U (u.b.key 1)) ∧
        (∀ j < 8,
          let l := Leg.read sPost (legPtrAt p (UInt64.ofNat j))
          (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ l.side = SIDE_FLAT) ∧
          (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
          (l.active ≠ 0 → l.market = u.b.key 1 ∨
            ∃ m0, c.accts l.market = some m0 ∧ (IsMktAcct w.progId m0 ∨ IsRetiredAcct w.progId m0))) ∧
        ∀ mk' M', mk' ≠ u.b.key 1 →
          sideRaw SIDE_LONG (svmPflLegs mk' sPost p) =
            sideRaw SIDE_LONG (svmPflLegs mk' (u.b.sPreCpi hCpi) p) ∧
          sideRaw SIDE_SHORT (svmPflLegs mk' sPost p) =
            sideRaw SIDE_SHORT (svmPflLegs mk' (u.b.sPreCpi hCpi) p) ∧
          unrealLong M' (svmPflLegs mk' sPost p) =
            unrealLong M' (svmPflLegs mk' (u.b.sPreCpi hCpi) p) ∧
          unrealShort M' (svmPflLegs mk' sPost p) =
            unrealShort M' (svmPflLegs mk' (u.b.sPreCpi hCpi) p) := by
      have hSvm1 : ∀ mk', svmPflLegs mk' s1 p =
          svmPflLegs mk' (u.b.sPreCpi hCpi) p := fun mk' => by
        unfold svmPflLegs
        exact congrArg (List.filter _) (List.map_congr_left fun j hj => by
          have hj8 : j < 8 := List.mem_range.mp hj
          exact hLegEq (UInt64.ofNat j) (by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
            exact hj8))
      have hWf1 : ∀ j < 8,
          let l := Leg.read s1 (legPtrAt p (UInt64.ofNat j))
          (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ l.side = SIDE_FLAT) ∧
          (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
          (l.active ≠ 0 → l.market = u.b.key 1 ∨
            ∃ m0, c.accts l.market = some m0 ∧ (IsMktAcct w.progId m0 ∨ IsRetiredAcct w.progId m0)) := by
        intro j hj
        dsimp only
        rw [hLegEq (UInt64.ofNat j) (by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          exact hj)]
        exact hWfS j hj
      have ok1 : MktDebtOk (Market.read s1 m)
          (svmPflLegs (u.b.key 1) s1 p ++ ext) (U (u.b.key 1)) := by
        rw [hMktEq, hSvm1 (u.b.key 1)]
        exact ok
      have hRes := claim_finish (world := w) (db := c) u'.pf hi hPayLe
        (hMktEq ▸ hSt) (hMktEq ▸ hFr0) hWf1 ok1 hRun
      refine ⟨hRes.1, hRes.2.1, fun mk' M' hne => ?_⟩
      have r := hRes.2.2 mk' M' hne
      rw [hSvm1 mk'] at r
      exact r
    rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨pay, s0, hPure, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hPure
      exact finish 0 _ _ (Nat.zero_le _) rfl (fun _ _ => rfl) h
    · obtain ⟨pay, mid, hp, h⟩ := (bind_ok_iff ..).mp h
      have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
        (k := 8) (by decide)
      obtain ⟨_, hVal, hStep⟩ := mulDiv64_step room hp
      have hCpiEq : serializeTxWithCpi c metas signers ix w.progId hCpi = u.b.sPreCpi hCpi := rfl
      have hPayLe : pay.toNat ≤ (Leg.read (u.b.sPreCpi hCpi) (legPtrAt p idx)).posPnl.toNat := by
        rw [hVal, hCpiEq]
        refine Nat.div_le_of_le_mul ?_
        calc _ * (Market.read (u.b.sPreCpi hCpi) m).resolvedNum.toNat
            ≤ _ * (Market.read (u.b.sPreCpi hCpi) m).resolvedDen.toNat := Nat.mul_le_mul_left _ hNumLe
          _ = (Market.read (u.b.sPreCpi hCpi) m).resolvedDen.toNat * _ := Nat.mul_comm _ _
      exact finish pay _ mid hPayLe
        (Market.read_eq_of_memStackOr u'.pf.vm hStep.2.1 fun _ _ h => h)
        (fun j hj => Leg.read_eq_of_memStackOr (u'.pf.leg hj).vl hStep.2.1 fun _ _ h => h) h
  have hMain := hBody (progOtherLegs1 w.progId (u.b.key 1) c pKeys (u.b.key 2)) (by
    have hP1 := progMarketLegs_perm_split1 (mk := u.b.key 1) inv.1
      (inv.2.1 (u.b.key 2) u.oP u.hP hPflPre) u.hP hPflPre
    have ok0 := mktDebtOk_perm hP1 (inv.2.2.2 (u.b.key 1) u.oM u.hM ⟨u.ownM, u.szM, u.magM⟩)
    rw [dmp_mkt_mem hs _, ← u.rdM, hSvmPre (u.b.key 1), svmPflLegs_eq_pflLegsFor hLegPre]
    exact ok0)
  have hRes := dmp_debtChainInv (dU := 0) u inv
    (fun x hx => (cert.1 x hx).trans (congrFun hs x)) (hInit.trans cert.2.1)
    hMain.2.1 (fun mk' M' hne => by
      have r := hMain.2.2 mk' M' hne
      rw [hSvmPre mk'] at r
      exact r)
    (fun ext ok => by
      have okCpi : MktDebtOk (Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1))
          (svmPflLegs (u.b.key 1) (u.b.sPreCpi hCpi) (u.b.dataPtr 2) ++ ext) (U (u.b.key 1)) := by
        rw [dmp_mkt_mem hs _, hSvmPre (u.b.key 1)]
        exact ok
      simpa only [Nat.add_zero] using (hBody ext okCpi).1)
  have hUEq : (fun k => if k = u.b.key 1 then U k + 0 else U k) = U := by
    funext k
    simp
  rwa [hUEq] at hRes

#print axioms claimResolved_preserves_debtChainInv

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtT1A."

end Percolator.Verify.TypedResolveDebtT1A
