import Percolator.Verify.AbstractWindDownLosingLegN

namespace Percolator.Verify.AbstractWindDownLosingLeg
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit
open AbstractWindDownComplete AbstractWindDownMulti TypedGeneralLiveness TypedMultiMarketOutageExit
open AbstractLiqForwardHelpers Percolator.Core.Kernels.Specs
/-- Combined permissionless step sequence for a portfolio with a losing leg (`sf > 0`) and mixed siblings:
    `bs.length + sols.length` steps of `IxOp.refreshLeg` (`probeBankrupt` + solvent refresh) followed by
    one `IxOp.clearDeadLeg` step with trailing markets, leaving the market drained by `losingClearedM`. -/
theorem probe_and_clear_losing_step (E : Pr) {dexKey mktKey : Pubkey} {c : Chain} {d m : ChainAcct}
    (j : Jb) (bs : List Pb) (sols : List RefreshSol) (trailing : List Pubkey)
    (en : WdEnv E.pid dexKey mktKey c d m)
    (ndTrail : (dexKey :: mktKey :: j.key :: trailing).Nodup)
    (ndRef : (bs.map Pb.mkt ++ sols.map RefreshSol.mkt).Nodup)
    (hj : c.accts j.key = some j.acct)
    (hidx : (j.idx.toNat :: (bs.map (·.idx.toNat) ++ sols.map (·.idx.toNat))).Nodup)
    (hb : ∀ b ∈ bs, c.accts b.mkt = some b.macct ∧ MAcc E.pid dexKey b.macct ∧
      Pk b.mkt (Market.readBytes b.macct.data) j.hdr (VW j.acct) b.idx ∧ b.mkt ∈ trailing)
    (hsol : SolAllFit E.pid dexKey c j.acct sols j.hdr ∧ ∀ s ∈ sols, s.mkt ∈ trailing)
    (own : j.acct.owner = E.pid) (size : j.acct.data.size = portfolioLayout.totalSize.toNat)
    (magic : j.hdr.magic = MAGIC_PORTFOLIO) (linked : j.hdr.dex = dexKey)
    (idxLt : j.idx.toNat < 8)
    (first : ∀ i < j.idx.toNat,
      (portfolioLayout.readSlotBytes j.acct.data i).active = 0 ∨
      (portfolioLayout.readSlotBytes j.acct.data i).marketId ≠ (Market.readBytes m.data).marketId)
    (target : j.leg.active ≠ 0 ∧ j.leg.marketId = (Market.readBytes m.data).marketId ∧
      j.leg.market = mktKey ∧ j.leg.side ≠ SIDE_FLAT ∧ 0 < j.leg.rawBasis.toNat)
    (trLen : trailing.length ≤ 8)
    (hTr : ∀ k ∈ trailing, TrailMktInfo E.pid c k)
    (hSibPre : ∀ i : Nat, i < 8 → i ≠ j.idx.toNat →
      let li := portfolioLayout.readSlotBytes j.acct.data i
      li.active ≠ 0 → li.side ≠ SIDE_FLAT →
      0 < li.rawBasis.toNat ∧
      ((∃ b ∈ bs, b.idx.toNat = i) ∨
        (∃ s ∈ sols, s.idx.toNat = i) ∨
        SiblingFresh c mktKey trailing (foldSolH j.acct j.hdr sols) li))
    (hBsCap : ∀ b ∈ bs,
      let Lb := portfolioLayout.readSlotBytes j.acct.data b.idx.toNat
      let Mb := Market.readBytes b.macct.data
      kSideOf Lb Mb < Lb.entryK ∧
      Lb.posPnl.toNat + (foldSolH j.acct j.hdr sols).capital.toNat + Lb.lockedMm.toNat < (lossOf Lb Mb).toNat)
    (hSolFits : ∀ s ∈ sols,
      let Ls := portfolioLayout.readSlotBytes j.acct.data s.idx.toNat
      let Ms := Market.readBytes s.macct.data
      (effNat Ls Ms * Ms.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
      marginReqNat (effNat Ls Ms) Ms.markPrice.toNat Ms.mmBps.toNat +
        adlDustNat (effNat Ls Ms) (if Ls.side = SIDE_LONG then Ms.oiLong else Ms.oiShort).toNat
          (if Ls.side = SIDE_LONG then Ms.rawBasisLong else Ms.rawBasisShort).toNat < 2 ^ 64)
    (hPostBounds :
      let D0 := Dex.readBytes d.data
      let M0 := Market.readBytes m.data
      let H1 := foldSolH j.acct j.hdr sols
      kSideOf j.leg M0 < j.leg.entryK ∧
      0 < (shortfallOf j.leg M0 H1).toNat ∧
      j.leg.rawBasis.toNat ≤ (if j.leg.side = SIDE_LONG then M0.rawBasisLong else M0.rawBasisShort).toNat ∧
      0 < M0.activeLegs.toNat ∧
      j.leg.posPnl.toNat ≤ M0.totalPosPnl.toNat ∧
      j.leg.lockedMm.toNat ≤ H1.totalLockedMm.toNat ∧
      H1.capital.toNat + H1.totalLockedMm.toNat < 2 ^ 64 ∧
      (j.leg.posPnl.toNat ≤ (lossOf j.leg M0).toNat ∧ (H1.capital + j.leg.lockedMm).toNat ≤ D0.totalCapital.toNat) ∧
      (bufChargeOf j.leg M0 H1).toNat ≤ D0.totalBuffer.toNat ∧
      M0.insurance.toNat + (bufChargeOf j.leg M0 H1).toNat + (H1.capital + j.leg.lockedMm).toNat < 2 ^ 64 ∧
      D0.totalInsurance.toNat + (bufChargeOf j.leg M0 H1).toNat + (H1.capital + j.leg.lockedMm).toNat < 2 ^ 64 ∧
      M0.realizedPool.toNat + (bufChargeOf j.leg M0 H1).toNat + (H1.capital + j.leg.lockedMm).toNat < 2 ^ 64 ∧
      D0.totalResidual.toNat + (bufChargeOf j.leg M0 H1).toNat + (H1.capital + j.leg.lockedMm).toNat < 2 ^ 64 ∧
      (effNat j.leg M0 * M0.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
      marginReqNat (effNat j.leg M0) M0.markPrice.toNat M0.mmBps.toNat < 2 ^ 64 ∧
      marginReqNat (effNat j.leg M0) M0.markPrice.toNat M0.mmBps.toNat +
        adlDustNat (effNat j.leg M0) (if j.leg.side = SIDE_LONG then M0.oiLong else M0.oiShort).toNat
          (if j.leg.side = SIDE_LONG then M0.rawBasisLong else M0.rawBasisShort).toNat < 2 ^ 64 ∧
      marginReqNat (effNat j.leg M0) M0.markPrice.toNat M0.imBps.toNat < 2 ^ 64 ∧
      marginReqNat (effNat j.leg M0) M0.markPrice.toNat M0.imBps.toNat +
        adlDustNat (effNat j.leg M0) (if j.leg.side = SIDE_LONG then M0.oiLong else M0.oiShort).toNat
          (if j.leg.side = SIDE_LONG then M0.rawBasisLong else M0.rawBasisShort).toNat < 2 ^ 64 ∧
      (if H1.totalMm ≥ j.leg.cachedMm then H1.totalMm - j.leg.cachedMm else 0).toNat +
        newMarginNat j.leg M0 M0.mmBps < 2 ^ 64 ∧
      (if H1.totalIm ≥ j.leg.cachedIm then H1.totalIm - j.leg.cachedIm else 0).toNat +
        newMarginNat j.leg M0 M0.imBps < 2 ^ 64) :
    let D0 := Dex.readBytes d.data
    let M0 := Market.readBytes m.data
    let H1 := foldSolH j.acct j.hdr sols
    ∃ c₁ c₂ d₂ m₂,
      (StepsNOp E IxOp.refreshLeg (bs.length + sols.length) c c₁ ∧
        ExactTxs E ((bs.map fun b => (probeMetas dexKey b.mkt j.key, probeIx)) ++
          (sols.map fun s => (op17Metas dexKey s.mkt j.key, refreshSolIx))) c c₁) ∧
      (StpOp E IxOp.clearDeadLeg c₁ c₂ ∧
        ExactTx E (trailMetas dexKey mktKey j.key trailing) clearDeadIx c₁ c₂) ∧
      WdEnv E.pid dexKey mktKey c₂ d₂ m₂ ∧
      Dex.readBytes d₂.data = losingClearedD D0 M0 j.leg H1 ∧
      Market.readBytes m₂.data = losingClearedM M0 j.leg H1 ∧
      (∃ f', c₂.accts j.key = some f' ∧ f'.owner = E.pid ∧ f'.data.size = j.acct.data.size ∧
        PortfolioHeader.readBytes f'.data = losingClearedH H1 j.leg ∧
        portfolioLayout.readSlotBytes f'.data j.idx.toNat = Core.Kernels.Specs.zeroLeg) ∧
      c₂.slot = c.slot ∧
      ∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ j.key → k ∉ bs.map Pb.mkt → k ∉ sols.map RefreshSol.mkt →
        c₂.accts k = c.accts k := by
  have hMemDiff (k : Pubkey) (hk : k ∈ trailing) := nodup_cons3_mem_ne ndTrail hk
  have hInTr : ∀ k ∈ bs.map Pb.mkt ++ sols.map RefreshSol.mkt, k ∈ trailing := fun k hk =>
    (List.mem_append.mp hk).elim
      (fun h => let ⟨b, hbM, hbEq⟩ := List.mem_map.mp h
        hbEq ▸ (hb b hbM).2.2.2)
      (fun h => let ⟨s, hsM, hsEq⟩ := List.mem_map.mp h
        hsEq ▸ hsol.2 s hsM)
  have hndBsSols : (dexKey :: j.key :: (bs.map Pb.mkt ++ sols.map RefreshSol.mkt)).Nodup :=
    List.nodup_cons.mpr ⟨fun e => (List.mem_cons.mp e).elim
      (fun h => (List.nodup_cons.mp ndTrail).1 (by simp [h])) (fun h => (hMemDiff dexKey (hInTr _ h)).1 rfl),
      List.nodup_cons.mpr ⟨fun h => (hMemDiff j.key (hInTr _ h)).2.2 rfl, ndRef⟩⟩
  have hidxN := List.nodup_cons.mp hidx
  obtain ⟨c1, d1, f1, R⟩ := probe_and_refresh_full E bs sols en.cdb hndBsSols en.hd hj
    ⟨en.od, own, en.sd, size, en.dmagic, magic, linked⟩ hidxN.2
    (fun b hbM => let ⟨h1, h2, h3, _⟩ := hb b hbM
      ⟨h1, h2, h3⟩) hsol.1
  have hm1 : c1.accts mktKey = some m :=
    (R.fr' mktKey (fun e => (List.nodup_cons.mp ndTrail).1 (e ▸ List.mem_cons_self ..))
      (fun e => (List.nodup_cons.mp (List.nodup_cons.mp ndTrail).2).1 (e ▸ List.mem_cons_self ..))
      (fun h => (hMemDiff mktKey (hInTr _ (List.mem_append_left _ h))).2.1 rfl)
      (fun h => (hMemDiff mktKey (hInTr _ (List.mem_append_right _ h))).2.1 rfl)).trans en.hm
  have hjSlot1 : portfolioLayout.readSlotBytes f1.data j.idx.toNat = j.leg :=
    R.sib' j.idx.toNat idxLt
      (fun b hbM e => hidxN.1 (List.mem_append_left _ (List.mem_map.mpr ⟨b, hbM, e⟩)))
      (fun s hsM e => hidxN.1 (List.mem_append_right _ (List.mem_map.mpr ⟨s, hsM, e⟩)))
  have hTr1 : ∀ k ∈ trailing, TrailMktInfo E.pid c1 k := fun k hk =>
    let ⟨a', ha', ho, hs, hm, _⟩ := R.trail_acct (fun b hbM => (hb b hbM).1)
      (fun s hsM => (SolAllFit.hm_mkt_of_mem hsol.1 s hsM).1) (hMemDiff k hk).1 (hMemDiff k hk).2.2 (hTr k hk)
    ⟨⟨a', ha', ho, hs, hm⟩⟩
  have hSib1 : ∀ i : Nat, i < 8 → i ≠ j.idx.toNat →
      let li := portfolioLayout.readSlotBytes f1.data i
      li.active ≠ 0 → li.side ≠ SIDE_FLAT →
      0 < li.rawBasis.toNat ∧ SiblingFresh c1 mktKey trailing (PortfolioHeader.readBytes f1.data) li := by
    intro i hi hne
    dsimp only
    intro ha1 hs1
    by_cases hexB : ∃ b ∈ bs, b.idx.toNat = i
    · obtain ⟨b, hbM, rfl⟩ := hexB
      obtain ⟨_, _, hpk, hMemTr⟩ := hb b hbM
      obtain ⟨rIdx, hRlt, hrIdxEq⟩ := List.mem_iff_getElem.mp hMemTr
      obtain ⟨m', hm1', _, hmRead⟩ := R.rmk' b hbM
      simp only [R.hbs' b hbM] at ha1 hs1 ⊢
      refine ⟨(hSibPre b.idx.toNat hi hne ha1 hs1).1,
        ⟨⟨⟨rIdx, hRlt⟩, hpk.target.2.2.1.trans hrIdxEq.symm⟩,
          hpk.target.2.2.1.symm ▸ (hMemDiff b.mkt hMemTr).2.1, R.slot'.symm, fun m'' hm'' => ?_⟩⟩
      have hmktB : (portfolioLayout.readSlotBytes j.acct.data b.idx.toNat).market = b.mkt := hpk.target.2.2.1
      rw [hmktB, hm1'] at hm''
      cases hm''
      have ⟨hB1, hB2⟩ := hBsCap b hbM
      generalize portfolioLayout.readSlotBytes j.acct.data b.idx.toNat = Lb at hB1 hB2 ⊢
      exact Or.inr ⟨by
        dsimp only
        decide, hmRead.symm ▸ hB1, R.rh'.symm ▸ hmRead.symm ▸ hB2⟩
    · by_cases hexS : ∃ s ∈ sols, s.idx.toNat = i
      · obtain ⟨s, hsM, rfl⟩ := hexS
        obtain ⟨m', hm1', -, hmRead', hActS, -, hMktS, hSideS, hRawS, hBkS, hSlotS, hEkS, hPoS, hCmS⟩ := R.hSols' s hsM
        obtain ⟨rIdx, hRlt, hrIdxEq⟩ := List.mem_iff_getElem.mp (hsol.2 s hsM)
        have hmMkt0 := (SolAllFit.hm_mkt_of_mem hsol.1 s hsM).2
        refine ⟨hRawS.symm ▸ (hSibPre s.idx.toNat hi hne (hActS ▸ ha1) (hSideS ▸ hs1)).1,
          ⟨⟨⟨rIdx, hRlt⟩, by rw [hMktS, hmMkt0, hrIdxEq]⟩,
            by rw [hMktS, hmMkt0]
               exact (hMemDiff s.mkt (hsol.2 s hsM)).2.1,
            hSlotS.trans R.slot'.symm, fun m'' hm'' => ?_⟩⟩
        rw [hMktS, hmMkt0, hm1'] at hm''
        cases hm''
        exact Or.inl (sib_sol_refresh_kind hmRead' R.slot' hSideS hRawS hBkS hEkS hPoS hCmS
          (hSolFits s hsM).1 (hSolFits s hsM).2)
      · rw [R.sib' i hi (fun b hbM e => hexB ⟨b, hbM, e⟩) (fun s hsM e => hexS ⟨s, hsM, e⟩)] at ha1 hs1 ⊢
        obtain ⟨hRp, hSf0Or⟩ := hSibPre i hi hne ha1 hs1
        have hSf0 := hSf0Or.elim (fun h => absurd h hexB) (fun h => h.elim (fun h => absurd h hexS) id)
        refine ⟨hRp, ⟨hSf0.idxTr, hSf0.neMkt, hSf0.stamped.trans R.slot'.symm, fun m'' hm'' => ?_⟩⟩
        obtain ⟨rIdx, hRlt⟩ := hSf0.idxTr
        have hk : (portfolioLayout.readSlotBytes j.acct.data i).market ∈ trailing :=
          hRlt.symm ▸ List.getElem_mem rIdx.isLt
        obtain ⟨a', ha', -, -, -, a0, ha0, hOr⟩ := R.trail_acct
          (fun b hbM => (hb b hbM).1) (fun s hsM => (SolAllFit.hm_mkt_of_mem hsol.1 s hsM).1)
          (hMemDiff _ hk).1 (hMemDiff _ hk).2.2 (hTr _ hk)
        cases hm''.symm.trans ha'
        rw [R.rh', R.slot']
        rcases hOr with hEq | ⟨s, _, -, hEq⟩
        · exact hEq ▸ hSf0.kind a0 ha0
        · have hK := hSf0.kind a0 ha0
          generalize Market.readBytes m''.data = M' at hEq ⊢
          generalize Market.readBytes a0.data = M0 at hEq hK ⊢
          generalize M0.totalPosPnl + winGain (portfolioLayout.readSlotBytes j.acct.data s.idx.toNat) M0 = dp at hEq
          subst hEq
          exact hK
  have hFirst1 : ∀ i < j.idx.toNat, (portfolioLayout.readSlotBytes f1.data i).active = 0 ∨
      (portfolioLayout.readSlotBytes f1.data i).marketId ≠ (Market.readBytes m.data).marketId := fun i hi => by
    by_cases hexB : ∃ b ∈ bs, b.idx.toNat = i
    · obtain ⟨b, hbM, rfl⟩ := hexB
      simpa only [R.hbs' b hbM] using first b.idx.toNat hi
    · by_cases hexS : ∃ s ∈ sols, s.idx.toNat = i
      · obtain ⟨s, hsM, rfl⟩ := hexS
        obtain ⟨-, -, -, -, hActS, hMidS, -⟩ := R.hSols' s hsM
        rw [hActS, hMidS]
        exact first s.idx.toNat hi
      · rw [R.sib' i (Nat.lt_trans hi idxLt) (fun b hbM e => hexB ⟨b, hbM, e⟩)
          (fun s hsM e => hexS ⟨s, hsM, e⟩)]
        exact first i hi
  have hL : ({ key := j.key, acct := f1, idx := j.idx : Jb }).leg = j.leg := hjSlot1
  have hH : ({ key := j.key, acct := f1, idx := j.idx : Jb }).hdr = foldSolH j.acct j.hdr sols := R.rh'
  have hj1 : LosingOk E.pid dexKey mktKey c1 (Dex.readBytes d1.data) (Market.readBytes m.data)
      ⟨j.key, f1, j.idx⟩ trailing := by
    rcases hPostBounds with
      ⟨p1, p2, p3, p4, p5, p6, p7, ⟨p8a, p8b⟩, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20⟩
    exact ⟨R.da'.fOwn, R.da'.fSize, R.da'.fMagic, R.da'.fDex, idxLt, hFirst1, hL.symm ▸ target, trLen, hTr1, hSib1,
      hL.symm ▸ p1, hL.symm ▸ hH.symm ▸ p2, hL.symm ▸ p3, p4, hL.symm ▸ p5, hL.symm ▸ hH.symm ▸ p6,
      hH.symm ▸ p7, ⟨hL.symm ▸ p8a, R.rd'.symm ▸ hL.symm ▸ hH.symm ▸ p8b⟩,
      R.rd'.symm ▸ hL.symm ▸ hH.symm ▸ p9, hL.symm ▸ hH.symm ▸ p10, R.rd'.symm ▸ hL.symm ▸ hH.symm ▸ p11,
      hL.symm ▸ hH.symm ▸ p12, R.rd'.symm ▸ hL.symm ▸ hH.symm ▸ p13,
      ⟨hL.symm ▸ p14, hL.symm ▸ p15, hL.symm ▸ p16, hL.symm ▸ p17, hL.symm ▸ p18,
       hL.symm ▸ hH.symm ▸ p19, hL.symm ▸ hH.symm ▸ p20⟩⟩
  obtain ⟨c2, d2, m2, st2, en2, rd2, rm2, ⟨f2, hf2, of2, sf2, rh2, rl2, _⟩, rslot2, fr2⟩ :=
    clear_losing_step E ⟨j.key, f1, j.idx⟩ trailing
      ⟨R.cdb', R.hd', hm1, R.da'.dOwn, en.om, R.da'.dSize, en.sm, R.da'.dMagic, en.mmagic, en.mdex, en.winddown⟩
      ndTrail R.hf' hj1
  exact ⟨c1, c2, d2, m2, R.st, st2, en2, by rw [rd2, R.rd', hL, hH], by rw [rm2, hL, hH],
    ⟨f2, hf2, of2, sf2.trans (R.da'.fSize.trans size.symm), by rw [rh2, hL, hH], rl2⟩,
    rslot2.trans R.slot', fun k h1 h2 h3 h4 h5 => (fr2 k h1 h2 h3).trans (R.fr' k h1 h3 h4 h5)⟩
end Percolator.Verify.AbstractWindDownLosingLeg
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownLosingLeg."
