import Percolator.Verify.AbstractWindDownLosingLegG

namespace Percolator.Verify.AbstractWindDownLosingLeg
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit
open AbstractWindDownComplete AbstractWindDownMulti TypedGeneralLiveness TypedMultiMarketOutageExit
open AbstractLiqForwardHelpers Percolator.Core.Kernels.Specs
theorem nodup_cons3_mem_ne {α : Type} {a b c : α} {xs : List α} (h : (a :: b :: c :: xs).Nodup)
    {k : α} (hk : k ∈ xs) : k ≠ a ∧ k ≠ b ∧ k ≠ c := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  exact ⟨fun e => h.1.2.2 (e ▸ hk), fun e => h.2.1.2 (e ▸ hk), fun e => h.2.2.1 (e ▸ hk)⟩

private theorem nodup_cons2_append {α : Type} {a b : α} {xs ys : List α} (h : (a :: b :: (xs ++ ys)).Nodup) :
    (a :: b :: xs).Nodup ∧ (a :: b :: ys).Nodup ∧
    (∀ x ∈ xs, x ≠ a ∧ x ≠ b ∧ x ∉ ys) ∧ (∀ y ∈ ys, y ≠ a ∧ y ≠ b ∧ y ∉ xs) :=
  let h1 := List.nodup_cons.mp h
  let h2 := List.nodup_cons.mp h1.2
  let h3 := List.nodup_append.mp h2.2
  ⟨h.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.sublist_append_left ..))),
    h.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.sublist_append_right ..))),
    fun x hx => ⟨fun e => h1.1 (List.mem_cons_of_mem _ (List.mem_append_left _ (e ▸ hx))),
      fun e => h2.1 (List.mem_append_left _ (e ▸ hx)), fun hy => h3.2.2 x hx x hy rfl⟩,
    fun y hy => ⟨fun e => h1.1 (List.mem_cons_of_mem _ (List.mem_append_right _ (e ▸ hy))),
      fun e => h2.1 (List.mem_append_right _ (e ▸ hy)), fun hx => h3.2.2 y hx y hy rfl⟩⟩

private theorem nodup_map_ne_head {α β : Type} {f : α → β} {x : α} {xs : List α}
    (h : ((x :: xs).map f).Nodup) {y : α} (hy : y ∈ xs) : f y ≠ f x :=
  fun e => (List.nodup_cons.mp h).1 (List.mem_map.mpr ⟨y, hy, e⟩)

private theorem nodup_map_append_disj {α β γ : Type} {f : α → γ} {g : β → γ} {xs : List α} {ys : List β}
    (h : (xs.map f ++ ys.map g).Nodup) {x : α} (hx : x ∈ xs) {y : β} (hy : y ∈ ys) : f x ≠ g y :=
  fun e => (List.nodup_append.mp h).2.2 (f x) (List.mem_map_of_mem hx) (g y) (List.mem_map_of_mem hy) e

abbrev SolLegPost (slot : UInt64) (L0 : Leg) (M0 : Market) (L1 : Leg) : Prop :=
  L1.active = L0.active ∧ L1.marketId = L0.marketId ∧ L1.market = L0.market ∧
  L1.side = L0.side ∧ L1.rawBasis = L0.rawBasis ∧ L1.bankruptMark = 0 ∧
  L1.lastRefreshSlot = slot ∧ L1.entryK = kSideOf L0 M0 ∧
  L1.postOracle = (if (M0.lastOracleSlot == slot) = true then 1 else 0) ∧
  L1.cachedMm.toNat = newMarginNat L0 M0 M0.mmBps

/-- Permissionless `sols.length`-step `RefreshLeg(optFlag = 0)` sequence refreshing all non-losing
    solvent sibling legs in distinct markets of one portfolio. -/
theorem refresh_solvent_sequence (E : Pr) {dexKey pflKey : Pubkey} :
    ∀ (sols : List RefreshSol) {c : Chain} {d f : ChainAcct},
      ChainDataBounded c → (dexKey :: pflKey :: sols.map RefreshSol.mkt).Nodup →
      c.accts dexKey = some d → c.accts pflKey = some f → Acc E.pid dexKey d f →
      (sols.map (·.idx.toNat)).Nodup →
      SolAllFit E.pid dexKey c f sols (PortfolioHeader.readBytes f.data) →
      ∃ c' d' f', (StepsNOp E IxOp.refreshLeg sols.length c c' ∧
        ExactTxs E (sols.map fun s => (op17Metas dexKey s.mkt pflKey, refreshSolIx)) c c') ∧ ChainDataBounded c' ∧
        c'.accts dexKey = some d' ∧ c'.accts pflKey = some f' ∧ Acc E.pid dexKey d' f' ∧
        Dex.readBytes d'.data = Dex.readBytes d.data ∧
        PortfolioHeader.readBytes f'.data = foldSolH f (PortfolioHeader.readBytes f.data) sols ∧
        (∀ s ∈ sols, ∃ m', c'.accts s.mkt = some m' ∧ MAcc E.pid dexKey m' ∧
          let L0 := portfolioLayout.readSlotBytes f.data s.idx.toNat
          let M0 := Market.readBytes s.macct.data
          let L1 := portfolioLayout.readSlotBytes f'.data s.idx.toNat
          Market.readBytes m'.data = { M0 with totalPosPnl := M0.totalPosPnl + winGain L0 M0 } ∧
          L1.active = L0.active ∧ L1.marketId = L0.marketId ∧ L1.market = L0.market ∧
          L1.side = L0.side ∧ L1.rawBasis = L0.rawBasis ∧ L1.bankruptMark = 0 ∧
          L1.lastRefreshSlot = c.slot ∧ L1.entryK = kSideOf L0 M0 ∧
          L1.postOracle = (if (M0.lastOracleSlot == c.slot) = true then 1 else 0) ∧
          L1.cachedMm.toNat = newMarginNat L0 M0 M0.mmBps) ∧
        (∀ j, j < 8 → (∀ s ∈ sols, s.idx.toNat ≠ j) →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
        c'.slot = c.slot ∧
        ∀ k, k ≠ dexKey → k ≠ pflKey → k ∉ sols.map RefreshSol.mkt → c'.accts k = c.accts k := by
  intro sols
  induction sols with
  | nil =>
    exact fun {c d f} cdb _ hd hf da _ _ => ⟨c, d, f, ⟨rfl, rfl⟩, cdb, hd, hf, da, rfl, rfl,
      fun _ h => absurd h List.not_mem_nil, fun _ _ _ => rfl, rfl, fun _ _ _ _ => rfl⟩
  | cons sol ss ih =>
    intro c d f cdb nd hf0 hf1 da hidx ⟨h0, hRest⟩
    obtain ⟨nd3, nd2, hneD, hneP, hnotIn⟩ := nodup_cons3_head nd
    obtain ⟨c1, d1, m1, f1, st1, cdb1, hd1, hm1, hf1', da1, ma1, rdx1, rm1, rh1,
        ⟨nM, nI, hnM, hnI, rs1⟩, sib1, rslot1, fr1⟩ :=
      refresh_sol_step E sol cdb nd3 hf0 hf1 da h0
    have neMkt (s' : RefreshSol) (hs' : s' ∈ ss) := nodup_cons3_mem_ne nd (List.mem_map_of_mem hs')
    have neIdx (s' : RefreshSol) (hs' : s' ∈ ss) := nodup_map_ne_head hidx hs'
    have hActNat (j : Nat) (hj : j < 8) :
        (portfolioLayout.readSlotBytes f1.data j).active = (portfolioLayout.readSlotBytes f.data j).active ∧
        (portfolioLayout.readSlotBytes f1.data j).marketId = (portfolioLayout.readSlotBytes f.data j).marketId := by
      by_cases e : j = sol.idx.toNat
      · subst e
        simp only [rs1, syncL, and_self]
      · rw [sib1 j hj e]
        exact ⟨rfl, rfl⟩
    have hFit1 : SolAllFit E.pid dexKey c1 f1 ss (PortfolioHeader.readBytes f1.data) := by
      rw [rh1]
      exact SolAllFit.congr ss _ hRest (fun s' hs' hlt =>
        ⟨fr1 s'.mkt (neMkt s' hs').1 (neMkt s' hs').2.2 (neMkt s' hs').2.1,
         sib1 s'.idx.toNat hlt (neIdx s' hs')⟩) hActNat
    obtain ⟨c2, d2, f2, st2, cdb2, hd2, hf2, da2, rdx2, rhd2, hSols2, sib2, rslot2, fr2⟩ :=
      ih cdb1 nd2 hd1 hf1' da1 (List.nodup_cons.mp hidx).2 hFit1
    refine ⟨c2, d2, f2, ⟨⟨c1, st1.1, st2.1⟩, ⟨c1, st1.2, st2.2⟩⟩, cdb2, hd2, hf2, da2,
      rdx2.trans rdx1, by
        rw [rhd2, rh1]
        exact foldSolH_congr ss _ (fun s' hs' => sib1 s'.idx.toNat (SolAllFit.lt_of_mem hRest s' hs') (neIdx s' hs')),
      fun s' hs' => ?_, fun j hj hne => (sib2 j hj fun s' hs' => hne s' (List.mem_cons_of_mem _ hs')).trans
        (sib1 j hj fun e => hne sol (List.mem_cons_self ..) e.symm),
      rslot2.trans rslot1, fun k h1 h2 h3 =>
        let h3' : k ≠ sol.mkt ∧ k ∉ ss.map RefreshSol.mkt := by simpa using h3
        (fr2 k h1 h2 h3'.2).trans (fr1 k h1 h3'.1 h2)⟩
    rcases List.mem_cons.mp hs' with rfl | h'
    · refine ⟨m1, (fr2 s'.mkt hneD hneP hnotIn).trans hm1, ma1, rm1, ?_⟩
      rw [sib2 s'.idx.toNat h0.lt neIdx, rs1]
      simp [syncL, hnM]
    · obtain ⟨m', hm', ma', hRestS⟩ := hSols2 s' h'
      have hsEq := sib1 s'.idx.toNat (SolAllFit.lt_of_mem hRest s' h') (neIdx s' h')
      rw [hsEq, rslot1] at hRestS
      exact ⟨m', hm', ma', hRestS⟩

private theorem probeBankrupt_seq_with_mkts (E : Pr) {dexKey pflKey : Pubkey} :
    ∀ (bs : List Pb) {c : Chain} {d f : ChainAcct}, ChainDataBounded c → (dexKey :: pflKey :: bs.map Pb.mkt).Nodup →
    c.accts dexKey = some d → c.accts pflKey = some f → Acc E.pid dexKey d f → (bs.map (·.idx.toNat)).Nodup →
    (∀ b ∈ bs, c.accts b.mkt = some b.macct ∧ MAcc E.pid dexKey b.macct ∧
      Pk b.mkt (Market.readBytes b.macct.data) (PortfolioHeader.readBytes f.data) (VW f) b.idx) →
    ∃ c' d' f', (StepsNOp E IxOp.refreshLeg bs.length c c' ∧
      ExactTxs E (bs.map fun b => (probeMetas dexKey b.mkt pflKey, probeIx)) c c') ∧
      ChainDataBounded c' ∧ c'.accts dexKey = some d' ∧
      c'.accts pflKey = some f' ∧ Acc E.pid dexKey d' f' ∧ Dex.readBytes d'.data = Dex.readBytes d.data ∧
      PortfolioHeader.readBytes f'.data = PortfolioHeader.readBytes f.data ∧
      (∀ b ∈ bs, portfolioLayout.readSlotBytes f'.data b.idx.toNat = { portfolioLayout.readSlotBytes f.data b.idx.toNat
        with bankruptMark := 1, lastRefreshSlot := c.slot }) ∧
      (∀ j, j < 8 → (∀ b ∈ bs, b.idx.toNat ≠ j) → portfolioLayout.readSlotBytes f'.data j =
        portfolioLayout.readSlotBytes f.data j) ∧
      (∀ b ∈ bs, ∃ m', c'.accts b.mkt = some m' ∧ MAcc E.pid dexKey m' ∧
        Market.readBytes m'.data = Market.readBytes b.macct.data) ∧
      c'.slot = c.slot ∧
      ∀ k, k ≠ dexKey → k ≠ pflKey → k ∉ bs.map Pb.mkt → c'.accts k = c.accts k := by
  intro bs
  induction bs with
  | nil =>
    exact fun {c d f} cdb _ hd hf da _ _ => ⟨c, d, f, ⟨rfl, rfl⟩, cdb, hd, hf, da, rfl, rfl,
      fun _ h => absurd h List.not_mem_nil, fun _ _ _ => rfl, fun _ h => absurd h List.not_mem_nil,
      rfl, fun _ _ _ _ => rfl⟩
  | cons b bs ih =>
    intro c d f cdb nd hd hf da hidx hb
    have hb0 := hb b (List.mem_cons_self ..)
    obtain ⟨nd3, ndTail, hneD, hneP, hnotIn⟩ := nodup_cons3_head nd
    obtain ⟨c1, d1, m1, f1, st, cdb1, hd1, hm1, hf1, da1, ma1, rdx, rm1, rhd, rslot, rsib, rcs, rfr⟩ :=
      op10_probeBankrupt_marks_leg E cdb nd3 hd hb0.1 hf da hb0.2.1 hb0.2.2
    have hbTail : ∀ b' ∈ bs, c1.accts b'.mkt = some b'.macct ∧ MAcc E.pid dexKey b'.macct ∧
        Pk b'.mkt (Market.readBytes b'.macct.data) (PortfolioHeader.readBytes f1.data) (VW f1) b'.idx := by
      intro b' hb'
      have hb'0 := hb b' (List.mem_cons_of_mem _ hb')
      have hne := nodup_cons3_mem_ne nd (List.mem_map_of_mem hb')
      refine ⟨(rfr b'.mkt hne.1 hne.2.2 hne.2.1).trans hb'0.1, hb'0.2.1, hb'0.2.2.congr (fun k hk => ?_) rhd⟩
      by_cases ek : k = b.idx.toNat
      · subst ek
        simp [VW, rslot, LegV]
      · simp [VW, rsib k hk ek]
    obtain ⟨c2, d2, f2, st2, cdb2, hd2, hf2, da2, rdx2, rhd2, hbs2, rsib2, rmk2, rcs2, rfr2⟩ :=
      ih cdb1 ndTail hd1 hf1 da1 (List.nodup_cons.mp hidx).2 hbTail
    refine ⟨c2, d2, f2, ⟨⟨c1, st.1, st2.1⟩, ⟨c1, st.2, st2.2⟩⟩, cdb2, hd2, hf2, da2,
      rdx2.trans rdx, rhd2.trans rhd, fun b' hb' => ?_,
      fun k hk hne => (rsib2 k hk fun b' hb' => hne b' (List.mem_cons_of_mem _ hb')).trans
        (rsib k hk fun e => hne b (List.mem_cons_self ..) e.symm),
      fun b' hb' => (List.mem_cons.mp hb').elim (fun e => e ▸ ⟨m1, (rfr2 b.mkt hneD hneP hnotIn).trans hm1, ma1, rm1⟩)
        (rmk2 b'),
      rcs2.trans rcs, fun k h1 h2 h3 =>
        let h3' : k ≠ b.mkt ∧ k ∉ bs.map Pb.mkt := by simpa using h3
        (rfr2 k h1 h2 h3'.2).trans (rfr k h1 h3'.1 h2)⟩
    rcases List.mem_cons.mp hb' with rfl | hb''
    · rw [rsib2 b'.idx.toNat hb0.2.2.lt (fun _ hx => nodup_map_ne_head hidx hx), rslot]
    · rw [hbs2 b' hb'', rsib b'.idx.toNat (hb b' (List.mem_cons_of_mem _ hb'')).2.2.lt
        (nodup_map_ne_head hidx hb''), rcs]

structure ProbeRefPost (E : Pr) (dexKey pflKey : Pubkey)
    (bs : List Pb) (sols : List RefreshSol) (c : Chain) (d f : ChainAcct)
    (c' : Chain) (d' f' : ChainAcct) : Prop where
  st : StepsNOp E IxOp.refreshLeg (bs.length + sols.length) c c' ∧
    ExactTxs E ((bs.map fun b => (probeMetas dexKey b.mkt pflKey, probeIx)) ++
      (sols.map fun s => (op17Metas dexKey s.mkt pflKey, refreshSolIx))) c c'
  cdb' : ChainDataBounded c'
  hd' : c'.accts dexKey = some d'
  hf' : c'.accts pflKey = some f'
  da' : Acc E.pid dexKey d' f'
  rd' : Dex.readBytes d'.data = Dex.readBytes d.data
  rh' : PortfolioHeader.readBytes f'.data = foldSolH f (PortfolioHeader.readBytes f.data) sols
  hbs' : ∀ b ∈ bs, portfolioLayout.readSlotBytes f'.data b.idx.toNat =
    { portfolioLayout.readSlotBytes f.data b.idx.toNat with bankruptMark := 1, lastRefreshSlot := c.slot }
  rmk' : ∀ b ∈ bs, ∃ m', c'.accts b.mkt = some m' ∧ MAcc E.pid dexKey m' ∧
    Market.readBytes m'.data = Market.readBytes b.macct.data
  hSols' : ∀ s ∈ sols, ∃ m', c'.accts s.mkt = some m' ∧ MAcc E.pid dexKey m' ∧
    let L0 := portfolioLayout.readSlotBytes f.data s.idx.toNat
    let M0 := Market.readBytes s.macct.data
    Market.readBytes m'.data = { M0 with totalPosPnl := M0.totalPosPnl + winGain L0 M0 } ∧
    SolLegPost c.slot L0 M0 (portfolioLayout.readSlotBytes f'.data s.idx.toNat)
  sib' : ∀ j, j < 8 → (∀ b ∈ bs, b.idx.toNat ≠ j) → (∀ s ∈ sols, s.idx.toNat ≠ j) →
    portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j
  slot' : c'.slot = c.slot
  fr' : ∀ k, k ≠ dexKey → k ≠ pflKey → k ∉ bs.map Pb.mkt → k ∉ sols.map RefreshSol.mkt → c'.accts k = c.accts k

theorem probe_and_refresh_full (E : Pr) {dexKey pflKey : Pubkey}
    (bs : List Pb) (sols : List RefreshSol) {c : Chain} {d f : ChainAcct}
    (cdb : ChainDataBounded c)
    (nd : (dexKey :: pflKey :: (bs.map Pb.mkt ++ sols.map RefreshSol.mkt)).Nodup)
    (hd : c.accts dexKey = some d) (hf : c.accts pflKey = some f) (da : Acc E.pid dexKey d f)
    (hidx : (bs.map (·.idx.toNat) ++ sols.map (·.idx.toNat)).Nodup)
    (hb : ∀ b ∈ bs, c.accts b.mkt = some b.macct ∧ MAcc E.pid dexKey b.macct ∧
      Pk b.mkt (Market.readBytes b.macct.data) (PortfolioHeader.readBytes f.data) (VW f) b.idx)
    (hsol : SolAllFit E.pid dexKey c f sols (PortfolioHeader.readBytes f.data)) :
    ∃ c' d' f', ProbeRefPost E dexKey pflKey bs sols c d f c' d' f' := by
  obtain ⟨ndBs, ndSols, hBsMkt, hSolsMkt⟩ := nodup_cons2_append nd
  obtain ⟨c1, d1, f1, st1, cdb1, hd1, hf1, da1, rdx1, rh1, hbs1, sib1, rmk1, hSlot1, fr1⟩ :=
    probeBankrupt_seq_with_mkts E bs cdb ndBs hd hf da (hidx.sublist (List.sublist_append_left ..)) hb
  have hAct1 : ∀ j < 8, (portfolioLayout.readSlotBytes f1.data j).active =
      (portfolioLayout.readSlotBytes f.data j).active ∧
      (portfolioLayout.readSlotBytes f1.data j).marketId =
      (portfolioLayout.readSlotBytes f.data j).marketId := fun j hj => by
    by_cases hex : ∃ b ∈ bs, b.idx.toNat = j
    · obtain ⟨b, hbMem, rfl⟩ := hex
      simp only [hbs1 b hbMem, and_self]
    · rw [sib1 j hj fun b hbMem e => hex ⟨b, hbMem, e⟩]
      exact ⟨rfl, rfl⟩
  have hFit1 : SolAllFit E.pid dexKey c1 f1 sols (PortfolioHeader.readBytes f1.data) := by
    rw [rh1]
    exact SolAllFit.congr sols _ hsol (fun s hs hlt =>
      let hm := hSolsMkt s.mkt (List.mem_map_of_mem hs)
      ⟨fr1 s.mkt hm.1 hm.2.1 hm.2.2,
       sib1 s.idx.toNat hlt fun b hbMem => nodup_map_append_disj hidx hbMem hs⟩) hAct1
  obtain ⟨c2, d2, f2, st2, cdb2, hd2, hf2, da2, rdx2, rh2, hSols2, sib2, rslot2, fr2⟩ :=
    refresh_solvent_sequence E sols cdb1 ndSols hd1 hf1 da1 (hidx.sublist (List.sublist_append_right ..)) hFit1
  refine ⟨c2, d2, f2, ⟨⟨stepsN_append E IxOp.refreshLeg bs.length sols.length c c1 c2 st1.1 st2.1,
      exactTxs_append E _ _ c c1 c2 st1.2 st2.2⟩,
    cdb2, hd2, hf2, da2, rdx2.trans rdx1, rh2.trans (rh1 ▸ foldSolH_congr sols _ fun s hs =>
      sib1 s.idx.toNat (SolAllFit.lt_of_mem hsol s hs) fun b hbMem => nodup_map_append_disj hidx hbMem hs),
    fun b hbMem => by
      rw [sib2 b.idx.toNat (hb b hbMem).2.2.lt fun s hs e => nodup_map_append_disj hidx hbMem hs e.symm, hbs1 b hbMem],
    fun b hbMem =>
      let ⟨m', hm1, ma', rm'⟩ := rmk1 b hbMem
      let hm := hBsMkt b.mkt (List.mem_map_of_mem hbMem)
      ⟨m', (fr2 b.mkt hm.1 hm.2.1 hm.2.2).trans hm1, ma', rm'⟩,
    fun s hs => by
      obtain ⟨m', hm', ma', hRestS⟩ := hSols2 s hs
      have hsEq := sib1 s.idx.toNat (SolAllFit.lt_of_mem hsol s hs) fun b hbMem => nodup_map_append_disj hidx hbMem hs
      rw [hsEq, hSlot1] at hRestS
      exact ⟨m', hm', ma', hRestS⟩,
    fun j hj hnb hns => (sib2 j hj hns).trans (sib1 j hj hnb),
    rslot2.trans hSlot1, fun k h1 h2 h3 h4 => (fr2 k h1 h2 h4).trans (fr1 k h1 h2 h3)⟩⟩

/-- Combined permissionless `RefreshLeg` sequence (`bs.length + sols.length` steps of `IxOp.refreshLeg`):
    first runs `probeBankrupt` (`optFlag = 2`) on all bankrupt legs `bs`, then runs `RefreshLeg(optFlag = 0)`
    on all non-losing solvent sibling legs `sols`. Leaves every bankrupt leg marked (`bankruptMark = 1,
    lastRefreshSlot = c.slot`), every solvent leg freshly stamped (`lastRefreshSlot = c.slot,
    bankruptMark = 0, entryK = kSide, postOracle, cachedMm`), and all other slots untouched. -/
theorem refresh_and_probe_siblings_sequence (E : Pr) {dexKey pflKey : Pubkey}
    (bs : List Pb) (sols : List RefreshSol) {c : Chain} {d f : ChainAcct}
    (cdb : ChainDataBounded c)
    (nd : (dexKey :: pflKey :: (bs.map Pb.mkt ++ sols.map RefreshSol.mkt)).Nodup)
    (hd : c.accts dexKey = some d) (hf : c.accts pflKey = some f) (da : Acc E.pid dexKey d f)
    (hidx : (bs.map (·.idx.toNat) ++ sols.map (·.idx.toNat)).Nodup)
    (hb : ∀ b ∈ bs, c.accts b.mkt = some b.macct ∧ MAcc E.pid dexKey b.macct ∧
      Pk b.mkt (Market.readBytes b.macct.data) (PortfolioHeader.readBytes f.data) (VW f) b.idx)
    (hsol : SolAllFit E.pid dexKey c f sols (PortfolioHeader.readBytes f.data)) :
    ∃ c' d' f', StepsNOp E IxOp.refreshLeg (bs.length + sols.length) c c' ∧
      ChainDataBounded c' ∧ c'.accts dexKey = some d' ∧ c'.accts pflKey = some f' ∧
      Acc E.pid dexKey d' f' ∧ Dex.readBytes d'.data = Dex.readBytes d.data ∧
      PortfolioHeader.readBytes f'.data = foldSolH f (PortfolioHeader.readBytes f.data) sols ∧
      (∀ b ∈ bs, portfolioLayout.readSlotBytes f'.data b.idx.toNat =
        { portfolioLayout.readSlotBytes f.data b.idx.toNat with
          bankruptMark := 1, lastRefreshSlot := c.slot }) ∧
      (∀ s ∈ sols, ∃ m', c'.accts s.mkt = some m' ∧ MAcc E.pid dexKey m' ∧
        let L0 := portfolioLayout.readSlotBytes f.data s.idx.toNat
        let M0 := Market.readBytes s.macct.data
        let L1 := portfolioLayout.readSlotBytes f'.data s.idx.toNat
        Market.readBytes m'.data = { M0 with totalPosPnl := M0.totalPosPnl + winGain L0 M0 } ∧
        L1.active = L0.active ∧ L1.marketId = L0.marketId ∧ L1.market = L0.market ∧
        L1.side = L0.side ∧ L1.rawBasis = L0.rawBasis ∧ L1.bankruptMark = 0 ∧
        L1.lastRefreshSlot = c.slot ∧ L1.entryK = kSideOf L0 M0 ∧
        L1.postOracle = (if (M0.lastOracleSlot == c.slot) = true then 1 else 0) ∧
        L1.cachedMm.toNat = newMarginNat L0 M0 M0.mmBps) ∧
      (∀ j, j < 8 → (∀ b ∈ bs, b.idx.toNat ≠ j) → (∀ s ∈ sols, s.idx.toNat ≠ j) →
        portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
      c'.slot = c.slot ∧
      ∀ k, k ≠ dexKey → k ≠ pflKey → k ∉ bs.map Pb.mkt → k ∉ sols.map RefreshSol.mkt →
        c'.accts k = c.accts k := by
  obtain ⟨c', d', f', R⟩ := probe_and_refresh_full E bs sols cdb nd hd hf da hidx hb hsol
  exact ⟨c', d', f', R.st.1, R.cdb', R.hd', R.hf', R.da', R.rd', R.rh', R.hbs', R.hSols', R.sib', R.slot',
    R.fr'⟩
end Percolator.Verify.AbstractWindDownLosingLeg
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownLosingLeg."
