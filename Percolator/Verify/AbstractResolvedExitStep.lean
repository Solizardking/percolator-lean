import Percolator.Verify.AbstractWindDownClaimDrain
import Percolator.Verify.AbstractTradeWire1

/-!
Single-step ordinary & final Op 17 (`ClaimResolved`) lemma for any unpaid claimant (Issue #193).
Exports `resolved_claim_step_of_mem`, `resolved_drain_list_via_step`, and `op17_stale_rejects_dispatch`.
-/

namespace Percolator.Verify.AbstractResolvedExitStep

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels.Specs
open TypedChainComposition TypedChainSums AbstractWindDownAndLiveness TypedOutageExit
open AbstractWindDownComplete AbstractWindDownPlan AbstractWindDownReachableAux
open AbstractWindDownBookBase AbstractWindDownBookTrace AbstractWindDownClaimInv
open AbstractTradeWire1

theorem perm_cons_of_mem {α : Type} {a : α} : ∀ {xs : List α}, a ∈ xs → ∃ rest, xs.Perm (a :: rest)
  | [], h => by cases h
  | x :: xs, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨xs, .refl _⟩
    · obtain ⟨rest, hp⟩ := perm_cons_of_mem h'
      exact ⟨x :: rest, (hp.cons x).trans (.swap a x rest)⟩

private theorem perm_sum_eq {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap x y l => simp [Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Well-formed unpaid claimant slot on resolved market `mk`. -/
abbrev ClaimantOk (w : TypedWorld) (mk : Pubkey) (c : AccountDb) (j : Jb) : Prop :=
  PortfolioAt w.progId w.dexKey c j.key j.acct ∧ j.idx.toNat < 8 ∧
  (legOf j.acct j.idx.toNat).active ≠ 0 ∧ (legOf j.acct j.idx.toNat).market = mk ∧
  0 < j.leg.posPnl.toNat

/-- Complete post-state witness for one scheduler-selected Op 17 `ClaimResolved` step. -/
structure ResolvedStepWitness (w : TypedWorld) (mk : Pubkey) (c : AccountDb) (m : ChainAcct)
    (j : Jb) (rest : List Jb) (c' : AccountDb) (d' m' f' : ChainAcct) (t : SvmState) : Prop where
  dispatch : Core.dispatch ACC_MEM_LO
    (serializeTx c (op17Metas w.dexKey mk j.key) [] op17Ix w.progId) = .ok () t
  commit : c' = commitTx c (op17Metas w.dexKey mk j.key) [] t
  stp : StpOp (worldPr w) IxOp.claimResolved c c'
  gb : GenesisBookInv w c'
  cdb : ChainDataBounded c'
  hd : c'.accts w.dexKey = some d'
  hm : MarketAt w.progId w.dexKey c' mk m'
  res : (mktOf m').status = STATUS_RESOLVED
  nodup : (w.dexKey :: mk :: rest.map Jb.key).Nodup
  sumPnl : (rest.map (·.leg.posPnl.toNat)).sum = (mktOf m').totalPosPnl.toNat
  restOk : ∀ j' ∈ rest, ClaimantOk w mk c' j'
  payEq : ∀ j' ∈ rest, j'.pay (mktOf m') = j'.pay (mktOf m)
  hf : c'.accts j.key = some f'
  pfAt : PortfolioAt w.progId w.dexKey c' j.key f'
  credit : pflOf f' = { j.hdr with capital := j.hdr.capital + UInt64.ofNat (j.pay (mktOf m)) }
  denPos : 0 < (mktOf m).resolvedDen.toNat
  capNoWrap : j.hdr.capital.toNat + j.pay (mktOf m) < 2 ^ 64
  capNat : (pflOf f').capital.toNat = j.hdr.capital.toNat + j.pay (mktOf m)
  noLeg : ∀ i < 8, (legOf f' i).active ≠ 0 → (legOf f' i).market ≠ mk
  finalZero : rest = [] → (mktOf m').totalPosPnl = 0 ∧ (mktOf m').realizedPool = 0
  frame : ∀ k, k ≠ w.dexKey → k ≠ mk → k ≠ j.key → c'.accts k = c.accts k

private theorem mem_le_sum_nat {α : Type} (f : α → Nat) {xs : List α} {a : α} (h : a ∈ xs) :
    f a ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (List.mem_cons.mp h).elim (fun e => e ▸ Nat.le_add_right ..)
      (fun h' => Nat.le_trans (ih h') (Nat.le_add_left ..))

private theorem no_leg_of_zero_pnl {w : TypedWorld} {mk pk : Pubkey} {c : AccountDb} {d m f : ChainAcct}
    (gb : GenesisBookInv w c) (hd : c.accts w.dexKey = some d) (hm : MarketAt w.progId w.dexKey c mk m)
    (hRes : (mktOf m).status = STATUS_RESOLVED) (hp : PortfolioAt w.progId w.dexKey c pk f)
    (hTp0 : (mktOf m).totalPosPnl = 0) :
    ∀ i < 8, (legOf f i).active ≠ 0 → (legOf f i).market ≠ mk := by
  obtain ⟨unpaid, _, hcok, hcomp, hSum, _, _⟩ := resolved_pool_ge_remaining_of_genesisBookInv gb hd hm hRes
  intro i hi hAct hMk
  have hIn := hcomp pk f hp i hi hAct hMk
  have hPos : 0 < (⟨pk, f, UInt64.ofNat i⟩ : Jb).leg.posPnl.toNat := (hcok _ hIn).2.1.target.2.2.2.2.2
  have hLe := mem_le_sum_nat (fun j : Jb => j.leg.posPnl.toNat) hIn
  rw [hSum, hTp0, UInt64.toNat_zero] at hLe
  omega

/-- Single-step ordinary and final Op 17 `ClaimResolved` lemma for any claimant `j ∈ cs`. -/
theorem resolved_claim_step_of_mem {w : TypedWorld} {mk : Pubkey} {cs : List Jb} {j : Jb}
    {c : AccountDb} {d m : ChainAcct} (gb : GenesisBookInv w c) (hcdb : ChainDataBounded c)
    (hd : c.accts w.dexKey = some d) (hm : MarketAt w.progId w.dexKey c mk m)
    (hRes : (mktOf m).status = STATUS_RESOLVED) (hnd : (w.dexKey :: mk :: cs.map Jb.key).Nodup)
    (hcs : ∀ j' ∈ cs, ClaimantOk w mk c j')
    (hSum : (cs.map (·.leg.posPnl.toNat)).sum = (mktOf m).totalPosPnl.toNat) (hMem : j ∈ cs) :
    ∃ rest c' d' m' f' t, cs.Perm (j :: rest) ∧ ResolvedStepWitness w mk c m j rest c' d' m' f' t := by
  obtain ⟨rest, hPerm⟩ := perm_cons_of_mem hMem
  have hndP := ((hPerm.map Jb.key).cons mk |>.cons w.dexKey).nodup_iff.mp hnd
  have hcsP : ∀ j' ∈ j :: rest, ClaimantOk w mk c j' := fun j' hj' => hcs j' (hPerm.mem_iff.mpr hj')
  have hSumP : ((j :: rest).map (·.leg.posPnl.toNat)).sum = (mktOf m).totalPosPnl.toNat :=
    (perm_sum_eq (hPerm.map _)).symm.trans hSum
  have hnd1 := List.nodup_cons.mp hndP
  have hnd2 := List.nodup_cons.mp hnd1.2
  have hnd3 := List.nodup_cons.mp hnd2.2
  have hjInfo := hcsP j (List.mem_cons_self ..)
  have hbd : AgaveTxBounds c (op17Metas w.dexKey mk j.key) [] op17Ix :=
    bounds_of_cdb _ _ _ hcdb (by simp [op17Metas]) (by decide)
  obtain ⟨_, _, _, _, _, hMul, _, hDen0⟩ := gb.book.2.1 mk m hm hRes
  have hDenNe : (mktOf m).resolvedDen ≠ 0 := fun h0 => by
    have hLe := mem_le_sum_nat (fun x : Jb => x.leg.posPnl.toNat) (xs := j :: rest) (List.mem_cons_self ..)
    rw [hSumP, hDen0 h0, UInt64.toNat_zero] at hLe
    exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hjInfo.2.2.2.2 hLe)
  have hDenPos : 0 < (mktOf m).resolvedDen.toNat :=
    Nat.pos_of_ne_zero fun h => hDenNe (UInt64.toNat_inj.mp (h.trans UInt64.toNat_zero.symm))
  have hPosLe : j.leg.posPnl.toNat ≤ (mktOf m).totalPosPnl.toNat := by
    simpa only [hSumP] using
      mem_le_sum_nat (fun x : Jb => x.leg.posPnl.toNat) (xs := j :: rest) (List.mem_cons_self ..)
  have hPayLe : j.pay (mktOf m) ≤ (mktOf m).realizedPool.toNat := by
    unfold Jb.pay
    have h1 := Nat.div_le_div_right (c := (mktOf m).resolvedDen.toNat)
      (Nat.le_trans (Nat.mul_le_mul_right _ hPosLe) hMul)
    rwa [Nat.mul_div_cancel _ hDenPos] at h1
  have hCapNoWrap : j.hdr.capital.toNat + j.pay (mktOf m) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hPayLe _) (gb.pflCap_add_pool_lt hd hm hjInfo.1)
  have hPayFits : j.pay (mktOf m) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left ..) hCapNoWrap
  have hCapNatOf : ∀ {f' : ChainAcct},
      pflOf f' = { j.hdr with capital := j.hdr.capital + UInt64.ofNat (j.pay (mktOf m)) } →
      (pflOf f').capital.toNat = j.hdr.capital.toNat + j.pay (mktOf m) := fun hCr => by
    rw [congrArg PortfolioHeader.capital hCr, UInt64.toNat_add,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt hPayFits, Nat.mod_eq_of_lt hCapNoWrap]
  cases rest with
  | nil =>
    have hFin : j.leg.posPnl = (mktOf m).totalPosPnl := by
      apply UInt64.toNat_inj.mp
      simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using hSumP
    obtain ⟨t, hDisp, hStp, gb',
        ⟨d', m', f', hd', hm', hf', _, om', of', sd', sm', sf', _, mm', md', st', tp', rp', rf'⟩, fr⟩ :=
      op17_claimResolved_final_of_genesisBookInv gb hd hm hRes hjInfo.1 hjInfo.2.1 hjInfo.2.2.1
        hjInfo.2.2.2.1 hbd hFin
    let c' := commitTx c (op17Metas w.dexKey mk j.key) [] t
    have hcdb' : ChainDataBounded c' := cdb_update3 hcdb hd hm.1 hjInfo.1.1 hd' hm' hf' sd' sm' sf' fr
    have hm'At : MarketAt w.progId w.dexKey c' mk m' :=
      ⟨hm', ⟨om', sm'.trans hm.2.1.2.1, mm'⟩, md'⟩
    have hf'At : PortfolioAt w.progId w.dexKey c' j.key f' :=
      ⟨hf', ⟨of', sf'.trans hjInfo.1.2.1.2.1, (congrArg PortfolioHeader.magic rf').trans hjInfo.1.2.1.2.2⟩,
        (congrArg PortfolioHeader.dex rf').trans hjInfo.1.2.2⟩
    have hndNil : (w.dexKey :: mk :: ([] : List Jb).map Jb.key).Nodup :=
      List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim (fun e => hnd1.1 (e ▸ List.mem_cons_self ..))
        (fun h' => False.elim (List.not_mem_nil h')),
        List.nodup_cons.mpr ⟨fun h => False.elim (List.not_mem_nil h), List.nodup_nil⟩⟩
    exact ⟨[], c', d', m', f', t, hPerm,
      ⟨hDisp, rfl, hStp, gb', hcdb', hd', hm'At, st', hndNil,
        by simp [tp'], (fun _ h => False.elim (List.not_mem_nil h)),
        (fun _ h => False.elim (List.not_mem_nil h)),
        hf', hf'At, rf', hDenPos, hCapNoWrap, hCapNatOf rf',
        no_leg_of_zero_pnl gb' hd' hm'At st' hf'At tp',
        (fun _ => ⟨tp', rp'⟩), fr⟩⟩
  | cons j2 rest2 =>
    have hPos2 : 0 < j2.leg.posPnl.toNat :=
      (hcsP j2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2.2.2.2
    have hRem : j.leg.posPnl.toNat < (mktOf m).totalPosPnl.toNat := by
      simp only [List.map_cons, List.sum_cons] at hSumP
      omega
    obtain ⟨t, hDisp, hStp, gb1,
        ⟨d1, m1, f1, hd1, hm1, hf1, _, om1, of1, sd1, sm1, sf1, _, rm1, rf1, rl1, roth1⟩, fr1⟩ :=
      op17_claimResolved_of_genesisBookInv gb hd hm hRes hjInfo.1 hjInfo.2.1 hjInfo.2.2.1
        hjInfo.2.2.2.1 hbd hRem
    let c1 := commitTx c (op17Metas w.dexKey mk j.key) [] t
    have hcdb1 : ChainDataBounded c1 := cdb_update3 hcdb hd hm.1 hjInfo.1.1 hd1 hm1 hf1 sd1 sm1 sf1 fr1
    have hm1At : MarketAt w.progId w.dexKey c1 mk m1 :=
      ⟨hm1, ⟨om1, sm1.trans hm.2.1.2.1, (congrArg Market.magic rm1).trans hm.2.1.2.2⟩,
        (congrArg Market.dex rm1).trans hm.2.2⟩
    have hf1At : PortfolioAt w.progId w.dexKey c1 j.key f1 :=
      ⟨hf1, ⟨of1, sf1.trans hjInfo.1.2.1.2.1, (congrArg PortfolioHeader.magic rf1).trans hjInfo.1.2.1.2.2⟩,
        (congrArg PortfolioHeader.dex rf1).trans hjInfo.1.2.2⟩
    have hRes1 : (mktOf m1).status = STATUS_RESOLVED := (congrArg Market.status rm1).trans hRes
    have hndRest : (w.dexKey :: mk :: (j2 :: rest2).map Jb.key).Nodup :=
      List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim (fun e => hnd1.1 (e ▸ List.mem_cons_self ..))
        (fun h' => hnd1.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))),
        List.nodup_cons.mpr ⟨fun h => hnd2.1 (List.mem_cons_of_mem _ h), hnd3.2⟩⟩
    have hcs1 : ∀ j' ∈ j2 :: rest2, ClaimantOk w mk c1 j' := fun j' hj' => by
      have hi' := hcsP j' (List.mem_cons_of_mem _ hj')
      have hm' : j'.key ∈ (j2 :: rest2).map Jb.key := List.mem_map_of_mem hj'
      exact ⟨⟨(fr1 j'.key (fun he => hnd1.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (he ▸ hm'))))
        (fun he => hnd2.1 (List.mem_cons_of_mem _ (he ▸ hm')))
        (fun he => hnd3.1 (he ▸ hm'))).trans hi'.1.1, hi'.1.2⟩, hi'.2⟩
    have hSum1 : ((j2 :: rest2).map (·.leg.posPnl.toNat)).sum = (mktOf m1).totalPosPnl.toNat := by
      rw [congrArg Market.totalPosPnl rm1, UInt64.toNat_sub_of_le _ (legOf j.acct j.idx.toNat).posPnl
        (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hRem))]
      simp only [List.map_cons, List.sum_cons] at hSumP ⊢
      change _ = (mktOf m).totalPosPnl.toNat - j.leg.posPnl.toNat
      omega
    have hPayEq1 : ∀ j' ∈ j2 :: rest2, j'.pay (mktOf m1) = j'.pay (mktOf m) := fun j' _ => by
      unfold Jb.pay
      rw [congrArg Market.resolvedNum rm1, congrArg Market.resolvedDen rm1]
    have hNoLeg1 : ∀ i < 8, (legOf f1 i).active ≠ 0 → (legOf f1 i).market ≠ mk := fun i hi hAct hMk => by
      by_cases hEq : i = j.idx.toNat
      · exact (hAct (hEq ▸ rl1 ▸ rfl))
      · rw [roth1 i hi hEq] at hAct hMk
        obtain ⟨_, _, _, _, hPflInv, hMktInv⟩ := gb.book.2.2
        have hBi := (hMktInv mk m hm).2.2.1
        exact hEq ((hPflInv j.key j.acct hjInfo.1).2.1 i j.idx.toNat hi hjInfo.2.1 hAct hjInfo.2.2.1
          (((hBi j.key j.acct hjInfo.1 i hi hAct).mp hMk).trans
            ((hBi j.key j.acct hjInfo.1 j.idx.toNat hjInfo.2.1 hjInfo.2.2.1).mp hjInfo.2.2.2.1).symm))
    exact ⟨j2 :: rest2, c1, d1, m1, f1, t, hPerm,
      ⟨hDisp, rfl, hStp, gb1, hcdb1, hd1, hm1At, hRes1, hndRest, hSum1, hcs1, hPayEq1,
        hf1, hf1At, rf1, hDenPos, hCapNoWrap, hCapNatOf rf1, hNoLeg1, (fun hNil => by cases hNil), fr1⟩⟩

private theorem resolved_drain_len_aux (w : TypedWorld) (mk : Pubkey) :
    ∀ (n : Nat) (cs : List Jb) {c : AccountDb} {d m : ChainAcct}, cs.length = n →
      GenesisBookInv w c → ChainDataBounded c → c.accts w.dexKey = some d →
      MarketAt w.progId w.dexKey c mk m → (mktOf m).status = STATUS_RESOLVED →
      (w.dexKey :: mk :: cs.map Jb.key).Nodup → (∀ j ∈ cs, ClaimantOk w mk c j) →
      (cs.map (·.leg.posPnl.toNat)).sum = (mktOf m).totalPosPnl.toNat →
      ∃ c' d' m', StepsNOp (worldPr w) IxOp.claimResolved n c c' ∧ GenesisBookInv w c' ∧
        ChainDataBounded c' ∧ c'.accts w.dexKey = some d' ∧
        MarketAt w.progId w.dexKey c' mk m' ∧ (mktOf m').totalPosPnl = 0
  | 0, cs, _, _, _, hLen, gb, hcdb, hd, hm, _, _, _, hSum => by
    cases List.eq_nil_of_length_eq_zero hLen
    exact ⟨_, _, _, rfl, gb, hcdb, hd, hm, UInt64.toNat_inj.mp (hSum.symm.trans (by simp))⟩
  | k + 1, [], _, _, _, hLen, _, _, _, _, _, _, _, _ => by simp at hLen
  | k + 1, j :: rest, c, d, m, hLen, gb, hcdb, hd, hm, hRes, hnd, hcs, hSum => by
    obtain ⟨r, c1, d1, m1, f1, t, hPerm, hw⟩ :=
      resolved_claim_step_of_mem gb hcdb hd hm hRes hnd hcs hSum (List.mem_cons_self ..)
    have hLenR : r.length = k := by
      have hEq := hPerm.length_eq
      simp only [List.length_cons] at hEq hLen
      omega
    obtain ⟨c', d', m', hStps, gb', hcdb', hd', hm', hTp0⟩ :=
      resolved_drain_len_aux w mk k r hLenR hw.gb hw.cdb hw.hd hw.hm hw.res hw.nodup hw.restOk hw.sumPnl
    exact ⟨c', d', m', ⟨c1, hw.stp, hStps⟩, gb', hcdb', hd', hm', hTp0⟩

/-- Regression client: sequential drain via `resolved_claim_step_of_mem`. -/
theorem resolved_drain_list_via_step {w : TypedWorld} {mk : Pubkey} (cs : List Jb)
    {c : AccountDb} {d m : ChainAcct} (gb : GenesisBookInv w c) (hcdb : ChainDataBounded c)
    (hd : c.accts w.dexKey = some d) (hm : MarketAt w.progId w.dexKey c mk m)
    (hRes : (mktOf m).status = STATUS_RESOLVED) (hnd : (w.dexKey :: mk :: cs.map Jb.key).Nodup)
    (hcs : ∀ j ∈ cs, ClaimantOk w mk c j)
    (hSum : (cs.map (·.leg.posPnl.toNat)).sum = (mktOf m).totalPosPnl.toNat) :
    ∃ c' d' m', StepsNOp (worldPr w) IxOp.claimResolved cs.length c c' ∧
      GenesisBookInv w c' ∧ ChainDataBounded c' ∧
      c'.accts w.dexKey = some d' ∧ MarketAt w.progId w.dexKey c' mk m' ∧
      (mktOf m').totalPosPnl = 0 :=
  resolved_drain_len_aux w mk cs.length cs rfl gb hcdb hd hm hRes hnd hcs hSum

/-- Stale Op 17 dispatch refusal: if `f` has no active leg for market `m.marketId`,
    `Core.dispatch` cannot succeed on `(op17Metas w.dexKey mk pk, op17Ix)`. -/
theorem op17_stale_rejects_dispatch {w : TypedWorld} {mk pk : Pubkey} {c : AccountDb}
    {m f : ChainAcct} (hm : MarketAt w.progId w.dexKey c mk m)
    (hp : PortfolioAt w.progId w.dexKey c pk f)
    (hNoLeg : ∀ i < 8, (legOf f i).active ≠ 0 → (legOf f i).marketId ≠ (mktOf m).marketId)
    (bounds : AgaveTxBounds c (op17Metas w.dexKey mk pk) [] op17Ix) {t : SvmState} :
    Core.dispatch ACC_MEM_LO (serializeTx c (op17Metas w.dexKey mk pk) [] op17Ix w.progId) ≠ .ok () t := by
  intro hOk
  have hOp : byteArrayRead op17Ix 0 = 17 := by decide
  rw [route_serialized bounds (by decide), hOp, ← serializeTxWithCpi_default] at hOk
  change Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO
    (serializeTxWithCpi c (op17Metas w.dexKey mk pk) [] op17Ix w.progId defaultCpiHandler) = .ok () t at hOk
  unfold Core.TradeAndLiqOps.handleClaimResolved at hOk
  obtain ⟨⟨dex, mkt, pfl, slice, prog⟩, parsed, hParse, h⟩ := (bind_ok_iff ..).mp hOk
  dsimp only at h
  obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix defaultCpiHandler bounds hParse hChk hR1 hR2
  obtain ⟨_, _, afterStatus⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨mid, hGetMid, findBody⟩ := SvmPeel.bind_pureM_ok (SvmPeel.bind_require_ok afterStatus).2
  rw [serializeTxWithCpi_default] at hGetMid findBody
  obtain ⟨idx, _, hFound, findTail⟩ := (bind_ok_iff ..).mp findBody
  rw [(findLegLoop_spec (h := hFound)).1] at findTail
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true (SvmPeel.bind_require_ok findTail).1)
  have hMatch := (findLegLoop_spec (h := hFound)).2.elim (fun ⟨_, _, hP, _⟩ => hP)
    fun ⟨hMax, _⟩ => absurd (hMax ▸ hi) (by decide)
  have hRd := AbstractKernelInvPfl.chain_leg_eq_read u.pf.vp u.agP hi
  rw [UInt64.ofNat_toNat, show u.oP = f from Option.some.inj (u.hP.symm.trans hp.1)] at hRd
  have hRdM := u.rdM
  rw [show u.oM = m from Option.some.inj (u.hM.symm.trans hm.1)] at hRdM
  have hMidEq : mid = (Market.read u.b.sPre (u.b.dataPtr 1)).marketId :=
    ((Market.get_marketId_ok_iff ..).mp hGetMid).1
  exact hNoLeg idx.toNat hi (hRd ▸ hMatch.1)
    ((congrArg Leg.marketId hRd).trans (hMatch.2.trans (hMidEq.trans (congrArg Market.marketId hRdM.symm))))

end Percolator.Verify.AbstractResolvedExitStep
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolvedExitStep."
