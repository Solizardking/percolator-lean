import Percolator.Verify.TypedMarketBookExtract

/-!
# RESOLVED-Market Claim Invariant from Genesis (Issue #146 Item 3)

Derives `realizedPool ≥ Σ remaining unpaid payouts` and `totalResidual ≥ Σ remaining unpaid payouts`
for ANY `STATUS_RESOLVED` market directly from `GenesisBookInv` (and thus from `CleanGenesis +
InitDexStep + VaultScopedTrace`), discharging EVERY arithmetic and structural premise of
`op17_claimResolved_constructive` (`payFits`, `payPool`, `payResidual`, `capFits`, `totalCapFits`,
`first`, `flat`, `raw = 0`, `den ≠ 0`) and `op17_claimResolved_final_sweep`, and draining ALL
remaining unpaid claimants sequentially via `StepsNOp ... IxOp.claimResolved`.
-/

namespace Percolator.Verify.TypedResolvedClaimInv

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels.Specs
open TypedChainComposition TypedChainSums TypedWindDownAndLiveness TypedWindDownTrace
open TypedOutageExit TypedWindDownComplete TypedWindDownMulti TypedGeneralLiveness
open TypedWindDownPlan TypedWindDownReachableAux TypedMarketBookBase TypedMarketBookTrace
open TypedMarketBookExtractAux TypedMarketBookExtract

private theorem mem_le_sum_nat {α : Type} (f : α → Nat) {xs : List α} {a : α} (h : a ∈ xs) :
    f a ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.le_add_right ..
    · exact Nat.le_trans (ih h') (Nat.le_add_left ..)

private theorem list_nil_of_pos_sum_zero {α : Type} {f : α → Nat} {xs : List α}
    (hpos : ∀ a ∈ xs, 0 < f a) (hzero : (xs.map f).sum = 0) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have hx := hpos x (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons] at hzero
    omega

/-- From `GenesisBookInv` on ANY `STATUS_RESOLVED` market, constructs the complete list of unpaid
    flat claimants and proves `Σ unpaid.posPnl = totalPosPnl` and
    `Σ unpaid.pay ≤ realizedPool ≤ totalResidual`. -/
theorem resolved_pool_ge_remaining_of_genesisBookInv {w : TypedWorld} {c : AccountDb}
    {d m : ChainAcct} {mk : Pubkey} (gb : GenesisBookInv w c)
    (hd : c.accts w.dexKey = some d) (hm : MarketAt w.progId w.dexKey c mk m)
    (hRes : (mktOf m).status = STATUS_RESOLVED) :
    ∃ unpaid : List Jb,
      (w.dexKey :: mk :: unpaid.map Jb.key).Nodup ∧
      (∀ j ∈ unpaid, c.accts j.key = some j.acct ∧
        COk w.progId w.dexKey mk (mktOf m) j ∧ j.leg.lockedMm = 0) ∧
      (∀ pk p, PortfolioAt w.progId w.dexKey c pk p → ∀ idx < 8,
        (legOf p idx).active ≠ 0 → (legOf p idx).market = mk →
        (⟨pk, p, UInt64.ofNat idx⟩ : Jb) ∈ unpaid) ∧
      (unpaid.map (·.leg.posPnl.toNat)).sum = (mktOf m).totalPosPnl.toNat ∧
      (unpaid.map (Jb.pay (mktOf m))).sum ≤ (mktOf m).realizedPool.toNat ∧
      (unpaid.map (Jb.pay (mktOf m))).sum ≤ (dexOf d).totalResidual.toNat := by
  obtain ⟨openJb, flatJb, eb⟩ := extract_book_of_genesisBookInv gb hd hm
  obtain ⟨_, _, _, _, hAl0, hMul, _, hDen0⟩ := gb.book.2.1 mk m hm hRes
  have hOpenNil : openJb = [] := by
    have hLen : openJb.length = 0 := by
      rw [← eb.legs, hAl0]
      rfl
    exact List.eq_nil_of_length_eq_zero hLen
  subst hOpenNil
  have hSum : (flatJb.map (·.leg.posPnl.toNat)).sum = (mktOf m).totalPosPnl.toNat := by
    have hp := eb.pnl
    simpa only [List.map_nil, List.sum_nil, Nat.zero_add] using hp
  have hPayLe : (flatJb.map (Jb.pay (mktOf m))).sum ≤ (mktOf m).realizedPool.toNat := by
    by_cases hDen : (mktOf m).resolvedDen = 0
    · have hTp0 : (mktOf m).totalPosPnl = 0 := hDen0 hDen
      have hNil : flatJb = [] :=
        list_nil_of_pos_sum_zero (fun j hj => (eb.flatOk j hj).2.2.2.2.2.2.2.2.2)
          (hSum.trans (congrArg UInt64.toNat hTp0))
      simp [hNil]
    · have hDenPos : 0 < (mktOf m).resolvedDen.toNat :=
        Nat.pos_of_ne_zero fun h => hDen (UInt64.toNat_inj.mp (h.trans UInt64.toNat_zero.symm))
      have h1 := TypedSequentialShortfall.map_div_sum_le (flatJb.map (·.leg.posPnl.toNat))
        (mktOf m).resolvedNum.toNat (mktOf m).resolvedDen.toNat hDenPos
      rw [List.map_map] at h1
      have h2 : (flatJb.map (Jb.pay (mktOf m))).sum ≤
          (mktOf m).totalPosPnl.toNat * (mktOf m).resolvedNum.toNat / (mktOf m).resolvedDen.toNat := by
        rw [← hSum]
        exact h1
      have h3 : (mktOf m).totalPosPnl.toNat * (mktOf m).resolvedNum.toNat / (mktOf m).resolvedDen.toNat ≤
          (mktOf m).realizedPool.toNat * (mktOf m).resolvedDen.toNat / (mktOf m).resolvedDen.toNat :=
        Nat.div_le_div_right hMul
      rw [Nat.mul_div_cancel _ hDenPos] at h3
      exact Nat.le_trans h2 h3
  refine ⟨flatJb, by simpa using eb.distinct, fun j hj => ?_, fun pk p hp idx hi hact hmk => ?_,
    hSum, hPayLe, Nat.le_trans hPayLe (gb.pool_le_totalResidual hd hm)⟩
  · obtain ⟨hp, hilt, hfirst, hact, hmid, hmk, hflat, hraw, hlk, hpos⟩ := eb.flatOk j hj
    exact ⟨hp.1, ⟨hp.2.1.1, hp.2.1.2.1, hp.2.1.2.2, hp.2.2, hilt, hfirst,
      ⟨hact, hmid, hmk, hflat, hraw, hpos⟩, gb.pflCap_add_pool_lt hd hm hp⟩, hlk⟩
  · rcases eb.complete pk p hp idx hi hact hmk with hIn | hIn
    · cases hIn
    · exact hIn

/-- Genesis-trace corollary: for any `STATUS_RESOLVED` market reachable from clean `InitDex` genesis,
    `realizedPool ≥ Σ remaining unpaid claims` and `totalResidual ≥ Σ remaining unpaid claims`. -/
theorem resolved_pool_ge_remaining_from_genesis (w : TypedWorld) {c0 c1 cN : AccountDb}
    {signers : List Pubkey} {mintKey payer mk : Pubkey} {m : ChainAcct}
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (initStep : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace)
    (hm : MarketAt w.progId w.dexKey cN mk m) (hRes : (mktOf m).status = STATUS_RESOLVED) :
    ∃ (d : ChainAcct) (unpaid : List Jb), cN.accts w.dexKey = some d ∧
      (w.dexKey :: mk :: unpaid.map Jb.key).Nodup ∧
      (∀ j ∈ unpaid, cN.accts j.key = some j.acct ∧
        COk w.progId w.dexKey mk (mktOf m) j ∧ j.leg.lockedMm = 0) ∧
      (unpaid.map (·.leg.posPnl.toNat)).sum = (mktOf m).totalPosPnl.toNat ∧
      (unpaid.map (Jb.pay (mktOf m))).sum ≤ (mktOf m).realizedPool.toNat ∧
      (unpaid.map (Jb.pay (mktOf m))).sum ≤ (dexOf d).totalResidual.toNat := by
  have gb := genesisBookInv_from_genesis w genesis initStep scope
  obtain ⟨d, _, hd, _⟩ := gb.gi.inv
  obtain ⟨unpaid, hnd, hcok, _, hsum, hp, hr⟩ := resolved_pool_ge_remaining_of_genesisBookInv gb hd hm hRes
  exact ⟨d, unpaid, hd, hnd, hcok, hsum, hp, hr⟩

/-- Non-final `ClaimResolved` (Op 17) from `GenesisBookInv`, discharging EVERY premise of
    `op17_claimResolved_constructive` (`payFits`, `payPool`, `payResidual`, `capFits`,
    `totalCapFits`, `first`, `flat`, `raw = 0`, `den ≠ 0`) and preserving `GenesisBookInv`. -/
theorem op17_claimResolved_of_genesisBookInv {w : TypedWorld} {c : AccountDb}
    {d m f : ChainAcct} {mk pk : Pubkey} {idx : UInt64} (gb : GenesisBookInv w c)
    (hd : c.accts w.dexKey = some d) (hm : MarketAt w.progId w.dexKey c mk m)
    (hRes : (mktOf m).status = STATUS_RESOLVED) (hp : PortfolioAt w.progId w.dexKey c pk f)
    (idxLt : idx.toNat < 8) (hAct : (legOf f idx.toNat).active ≠ 0)
    (hMkt : (legOf f idx.toNat).market = mk)
    (bounds : AgaveTxBounds c (op17Metas w.dexKey mk pk) [] op17Ix)
    (pnlRemains : (legOf f idx.toNat).posPnl.toNat < (mktOf m).totalPosPnl.toNat) :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c (op17Metas w.dexKey mk pk) [] op17Ix w.progId) = .ok () t ∧
      let post := commitTx c (op17Metas w.dexKey mk pk) [] t
      let pay : UInt64 := UInt64.ofNat ((legOf f idx.toNat).posPnl.toNat *
        (mktOf m).resolvedNum.toNat / (mktOf m).resolvedDen.toNat)
      StpOp (worldPr w) IxOp.claimResolved c post ∧ GenesisBookInv w post ∧
      (∃ d' m' f', post.accts w.dexKey = some d' ∧ post.accts mk = some m' ∧ post.accts pk = some f' ∧
        d'.owner = w.progId ∧ m'.owner = w.progId ∧ f'.owner = w.progId ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        dexOf d' = { dexOf d with
          totalResidual := (dexOf d).totalResidual - pay,
          totalCapital := (dexOf d).totalCapital + pay } ∧
        mktOf m' = { mktOf m with
          realizedPool := (mktOf m).realizedPool - pay,
          totalPosPnl := (mktOf m).totalPosPnl - (legOf f idx.toNat).posPnl } ∧
        pflOf f' = { pflOf f with capital := (pflOf f).capital + pay } ∧
        legOf f' idx.toNat = Core.Kernels.Specs.zeroLeg ∧
        (∀ j, j < 8 → j ≠ idx.toNat → legOf f' j = legOf f j)) ∧
      ∀ key, key ≠ w.dexKey → key ≠ mk → key ≠ pk → post.accts key = c.accts key := by
  obtain ⟨unpaid, hnd, hcokAll, hcomp, _, hPayPoolAll, hPayResAll⟩ :=
    resolved_pool_ge_remaining_of_genesisBookInv gb hd hm hRes
  obtain ⟨_, _, _, _, _, _, _, hDen0⟩ := gb.book.2.1 mk m hm hRes
  obtain ⟨d0, _, hd0, ⟨od, sd, dm⟩, _⟩ := gb.gi.inv
  cases Option.some.inj (hd.symm.trans hd0)
  have hIn : (⟨pk, f, UInt64.ofNat idx.toNat⟩ : Jb) ∈ unpaid := hcomp pk f hp idx.toNat idxLt hAct hMkt
  have hIdxEq : UInt64.ofNat idx.toNat = idx := UInt64.ofNat_toNat
  rw [hIdxEq] at hIn
  obtain ⟨_, hcok, hlk0⟩ := hcokAll ⟨pk, f, idx⟩ hIn
  have hDist3 : [w.dexKey, mk, pk].Nodup := by
    have hnd1 := List.nodup_cons.mp hnd
    have hnd2 := List.nodup_cons.mp hnd1.2
    have hmem : pk ∈ unpaid.map Jb.key := List.mem_map.mpr ⟨⟨pk, f, idx⟩, hIn, rfl⟩
    refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_,
      List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩
    · rcases List.mem_cons.mp h with rfl | h'
      · exact hnd1.1 (List.mem_cons_self ..)
      · exact hnd1.1 (List.mem_cons_of_mem _ ((List.mem_singleton.mp h') ▸ hmem))
    · exact hnd2.1 ((List.mem_singleton.mp h) ▸ hmem)
  have hDenNe : (mktOf m).resolvedDen ≠ 0 := fun h => by
    have hTp0 := hDen0 h
    rw [hTp0] at pnlRemains
    exact Nat.not_lt_zero _ pnlRemains
  have hPayLe : Jb.pay (mktOf m) ⟨pk, f, idx⟩ ≤ (mktOf m).realizedPool.toNat :=
    Nat.le_trans (mem_le_sum_nat (Jb.pay (mktOf m)) hIn) hPayPoolAll
  have hPayRes : Jb.pay (mktOf m) ⟨pk, f, idx⟩ ≤ (dexOf d).totalResidual.toNat :=
    Nat.le_trans (mem_le_sum_nat (Jb.pay (mktOf m)) hIn) hPayResAll
  have hPayFits : Jb.pay (mktOf m) ⟨pk, f, idx⟩ < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hPayLe (mktOf m).realizedPool.toNat_lt
  have hCapFits : (pflOf f).capital.toNat + Jb.pay (mktOf m) ⟨pk, f, idx⟩ < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hPayLe _) (gb.pflCap_add_pool_lt hd hm hp)
  have hTotCapFits : (dexOf d).totalCapital.toNat + Jb.pay (mktOf m) ⟨pk, f, idx⟩ < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hPayLe _) (gb.cap_add_pool_lt hd hm)
  obtain ⟨t, ok, ⟨d', m', f', hd', hm', hf', od', om', of', sd', sm', sf', rd', rm', rf', rl', roth⟩, fr⟩ :=
    op17_claimResolved_constructive c w.progId w.dexKey mk pk d m f bounds hDist3 hd hm.1 hp.1
      ⟨od, hm.2.1.1, hp.2.1.1⟩ ⟨sd, hm.2.1.2.1, hp.2.1.2.1⟩ ⟨dm, hm.2.1.2.2, hp.2.1.2.2⟩
      ⟨hm.2.2, hp.2.2⟩ hRes idx idxLt hcok.first hcok.target hDenNe hPayFits hPayLe hPayRes
      hCapFits hTotCapFits pnlRemains
  have hStp : StpOp (worldPr w) IxOp.claimResolved c (commitTx c (op17Metas w.dexKey mk pk) [] t) :=
    ⟨agaveStep_of_dispatch_ok bounds ok (by simp), _, _, t, bounds, by decide, by decide, ok, rfl⟩
  have hNonOut : IxOp.claimResolved ≠ 7 ∧ IxOp.claimResolved ≠ 9 ∧ IxOp.claimResolved ≠ 12 ∧
      IxOp.claimResolved ≠ 21 ∧ IxOp.claimResolved ≠ 25 := by decide
  have gb' := genesisBookInv_stpOp hNonOut gb hStp
  rw [ite_eq_left hlk0] at rl'
  exact ⟨t, ok, hStp, gb', ⟨d', m', f', hd', hm', hf', od', om', of', sd', sm', sf', rd', rm', rf', rl', roth⟩, fr⟩

/-- Final `ClaimResolved` (Op 17 + dust sweep) from `GenesisBookInv`, discharging EVERY arithmetic
    and structural premise of `op17_claimResolved_final_sweep` and preserving `GenesisBookInv`. -/
theorem op17_claimResolved_final_of_genesisBookInv {w : TypedWorld} {c : AccountDb}
    {d m f : ChainAcct} {mk pk : Pubkey} {idx : UInt64} (gb : GenesisBookInv w c)
    (hd : c.accts w.dexKey = some d) (hm : MarketAt w.progId w.dexKey c mk m)
    (hRes : (mktOf m).status = STATUS_RESOLVED) (hp : PortfolioAt w.progId w.dexKey c pk f)
    (idxLt : idx.toNat < 8) (hAct : (legOf f idx.toNat).active ≠ 0)
    (hMkt : (legOf f idx.toNat).market = mk)
    (bounds : AgaveTxBounds c (op17Metas w.dexKey mk pk) [] op17Ix)
    (hFinal : (legOf f idx.toNat).posPnl = (mktOf m).totalPosPnl)
    (insAuth : (mktOf m).insuranceAuth ≠ Pubkey.zero) (bufAuth : (mktOf m).bufferAuth ≠ Pubkey.zero) :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c (op17Metas w.dexKey mk pk) [] op17Ix w.progId) = .ok () t ∧
      let post := commitTx c (op17Metas w.dexKey mk pk) [] t
      let pay : UInt64 := UInt64.ofNat ((legOf f idx.toNat).posPnl.toNat *
        (mktOf m).resolvedNum.toNat / (mktOf m).resolvedDen.toNat)
      let rem : UInt64 := (mktOf m).realizedPool - pay
      StpOp (worldPr w) IxOp.claimResolved c post ∧ GenesisBookInv w post ∧
      (∃ d' m' f', post.accts w.dexKey = some d' ∧ post.accts mk = some m' ∧ post.accts pk = some f' ∧
        d'.owner = w.progId ∧ m'.owner = w.progId ∧ f'.owner = w.progId ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        dexOf d' = { dexOf d with
          totalResidual := ((dexOf d).totalResidual - pay) - rem,
          totalCapital := (dexOf d).totalCapital + pay,
          totalInsurance := (dexOf d).totalInsurance + rem } ∧
        mktOf m' = { mktOf m with
          realizedPool := 0, totalPosPnl := 0,
          insurance := (mktOf m).insurance + rem, insFronted := 0 } ∧
        pflOf f' = { pflOf f with capital := (pflOf f).capital + pay } ∧
        legOf f' idx.toNat = Core.Kernels.Specs.zeroLeg ∧
        (∀ j, j < 8 → j ≠ idx.toNat → legOf f' j = legOf f j)) ∧
      ∀ key, key ≠ w.dexKey → key ≠ mk → key ≠ pk → post.accts key = c.accts key := by
  obtain ⟨unpaid, hnd, hcokAll, hcomp, _, hPayPoolAll, hPayResAll⟩ :=
    resolved_pool_ge_remaining_of_genesisBookInv gb hd hm hRes
  obtain ⟨_, _, _, _, _, _, _, hDen0⟩ := gb.book.2.1 mk m hm hRes
  obtain ⟨d0, _, hd0, ⟨od, sd, dm⟩, _⟩ := gb.gi.inv
  cases Option.some.inj (hd.symm.trans hd0)
  have hIn : (⟨pk, f, UInt64.ofNat idx.toNat⟩ : Jb) ∈ unpaid := hcomp pk f hp idx.toNat idxLt hAct hMkt
  have hIdxEq : UInt64.ofNat idx.toNat = idx := UInt64.ofNat_toNat
  rw [hIdxEq] at hIn
  obtain ⟨_, hcok, hlk0⟩ := hcokAll ⟨pk, f, idx⟩ hIn
  have hDist3 : [w.dexKey, mk, pk].Nodup := by
    have hnd1 := List.nodup_cons.mp hnd
    have hnd2 := List.nodup_cons.mp hnd1.2
    have hmem : pk ∈ unpaid.map Jb.key := List.mem_map.mpr ⟨⟨pk, f, idx⟩, hIn, rfl⟩
    refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_,
      List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩
    · rcases List.mem_cons.mp h with rfl | h'
      · exact hnd1.1 (List.mem_cons_self ..)
      · exact hnd1.1 (List.mem_cons_of_mem _ ((List.mem_singleton.mp h') ▸ hmem))
    · exact hnd2.1 ((List.mem_singleton.mp h) ▸ hmem)
  have hDenNe : (mktOf m).resolvedDen ≠ 0 := fun h => by
    have hTp0 := hDen0 h
    have hPos : 0 < (legOf f idx.toNat).posPnl.toNat := hcok.target.2.2.2.2.2
    rw [hFinal, hTp0] at hPos
    exact Nat.lt_irrefl 0 hPos
  have hPayLe : Jb.pay (mktOf m) ⟨pk, f, idx⟩ ≤ (mktOf m).realizedPool.toNat :=
    Nat.le_trans (mem_le_sum_nat (Jb.pay (mktOf m)) hIn) hPayPoolAll
  have hPayRes : Jb.pay (mktOf m) ⟨pk, f, idx⟩ ≤ (dexOf d).totalResidual.toNat :=
    Nat.le_trans (mem_le_sum_nat (Jb.pay (mktOf m)) hIn) hPayResAll
  have hPayFits : Jb.pay (mktOf m) ⟨pk, f, idx⟩ < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hPayLe (mktOf m).realizedPool.toNat_lt
  have hCapFits : (pflOf f).capital.toNat + Jb.pay (mktOf m) ⟨pk, f, idx⟩ < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hPayLe _) (gb.pflCap_add_pool_lt hd hm hp)
  have hTotCapFits : (dexOf d).totalCapital.toNat + Jb.pay (mktOf m) ⟨pk, f, idx⟩ < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hPayLe _) (gb.cap_add_pool_lt hd hm)
  have hPayNat : (UInt64.ofNat (Jb.pay (mktOf m) ⟨pk, f, idx⟩)).toNat = Jb.pay (mktOf m) ⟨pk, f, idx⟩ := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hPayFits]
  have hRemLe : ((mktOf m).realizedPool - UInt64.ofNat (Jb.pay (mktOf m) ⟨pk, f, idx⟩)).toNat ≤
      (mktOf m).realizedPool.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hPayNat.symm ▸ hPayLe))]
    exact Nat.sub_le ..
  have hInsFits : (mktOf m).insurance.toNat +
      ((mktOf m).realizedPool - UInt64.ofNat (Jb.pay (mktOf m) ⟨pk, f, idx⟩)).toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hRemLe _) (gb.ins_add_pool_lt hd hm)
  have hTotInsFits : (dexOf d).totalInsurance.toNat +
      ((mktOf m).realizedPool - UInt64.ofNat (Jb.pay (mktOf m) ⟨pk, f, idx⟩)).toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hRemLe _) (gb.tins_add_pool_lt hd hm)
  obtain ⟨t, _, ok, ⟨d', m', f', hd', hm', hf', od', om', of', sd', sm', sf', rd', rm', rf', rl', roth⟩, fr⟩ :=
    op17_claimResolved_final_sweep c w.progId w.dexKey mk pk d m f bounds hDist3 hd hm.1 hp.1
      ⟨od, hm.2.1.1, hp.2.1.1⟩ ⟨sd, hm.2.1.2.1, hp.2.1.2.1⟩ ⟨dm, hm.2.1.2.2, hp.2.1.2.2⟩
      ⟨hm.2.2, hp.2.2⟩ hRes idx idxLt hcok.first hcok.target hDenNe hPayFits hPayLe hPayRes
      hCapFits hTotCapFits hFinal (gb.pool_le_totalResidual hd hm) insAuth bufAuth hInsFits hTotInsFits
  have hStp : StpOp (worldPr w) IxOp.claimResolved c (commitTx c (op17Metas w.dexKey mk pk) [] t) :=
    ⟨agaveStep_of_dispatch_ok bounds ok (by simp), _, _, t, bounds, by decide, by decide, ok, rfl⟩
  have hNonOut : IxOp.claimResolved ≠ 7 ∧ IxOp.claimResolved ≠ 9 ∧ IxOp.claimResolved ≠ 12 ∧
      IxOp.claimResolved ≠ 21 ∧ IxOp.claimResolved ≠ 25 := by decide
  have gb' := genesisBookInv_stpOp hNonOut gb hStp
  rw [ite_eq_left hlk0] at rl'
  exact ⟨t, ok, hStp, gb', ⟨d', m', f', hd', hm', hf', od', om', of', sd', sm', sf', rd', rm', rf', rl', roth⟩, fr⟩

#print axioms resolved_pool_ge_remaining_of_genesisBookInv
#print axioms resolved_pool_ge_remaining_from_genesis
#print axioms op17_claimResolved_of_genesisBookInv
#print axioms op17_claimResolved_final_of_genesisBookInv

end Percolator.Verify.TypedResolvedClaimInv

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolvedClaimInv."
