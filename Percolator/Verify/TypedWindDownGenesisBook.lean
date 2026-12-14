import Percolator.Verify.TypedWindDownGenesisStep
import Percolator.Verify.TypedWindDownZeroPnlResolve

/-!
# Genesis-Constructed Wind-Down Book & Flat-Claimant Composed Exit (Issue #146 Items 1–3)

Eliminates ALL assumed book/PnL/headroom caller premises (`es`, `hBook`, `hExactPnl`,
`BookHeadroom`, `ResolveHeadroom`) from wind-down exit:
1. Extracts BOTH open legs (`openJb`) AND flat `posPnl > 0` claimants (`flatJb`) directly from
   `GenesisBookInv` (derived from `CleanGenesis + InitDexStep + VaultScopedTrace` across all 21
   live `Core.dispatch` ops).
2. Drains all open legs via `FullDrainTrace` while preserving every flat claimant untouched.
3. Resolves the drained market via `ResolveMarket` (Op 16) and drains ALL unpaid claimants
   — BOTH post-drain open winners AND untouched flat `posPnl > 0` winners — via `ClaimResolved`
   (Op 17), discharging `pool ≥ Σ unpaid payouts` and `totalResidual ≥ Σ unpaid payouts` directly
   from `GenesisBookInv`.
-/

namespace Percolator.Verify.TypedWindDownGenesisBook

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify Percolator Percolator.Core.Kernels.Specs
open TypedChainComposition TypedChainSums
open TypedWindDownAndLiveness TypedWindDownTrace TypedOutageExit TypedWindDownComplete TypedWindDownMulti
open TypedGeneralLiveness TypedWindDownLosingLeg TypedWindDownLosingComplete TypedWindDownClearClaim
open TypedOiLeRawBase TypedWindDownZeroOiMath TypedWindDownZeroOiDrain TypedWindDownPlan
open TypedWindDownReachableAux TypedWindDownBookBase TypedWindDownBookStep TypedWindDownBookEntry
open TypedWindDownZeroPnlSweep TypedWindDownZeroPnlResolve
open TypedMarketBookBase TypedMarketBookTrace TypedMarketBookExtractAux TypedMarketBookExtract
open TypedResolvedClaimInv TypedResolvedClaimDrain TypedWindDownGenesisBookAux TypedWindDownGenesisStep
open Classical

private theorem resolveMarket_nonOut :
    IxOp.resolveMarket ≠ 7 ∧ IxOp.resolveMarket ≠ 9 ∧ IxOp.resolveMarket ≠ 12 ∧
    IxOp.resolveMarket ≠ 21 ∧ IxOp.resolveMarket ≠ 25 := by decide

private theorem claimResolved_nonOut :
    IxOp.claimResolved ≠ 7 ∧ IxOp.claimResolved ≠ 9 ∧ IxOp.claimResolved ≠ 12 ∧
    IxOp.claimResolved ≠ 21 ∧ IxOp.claimResolved ≠ 25 := by decide

/-- End-to-end wind-down drain -> resolve -> claim-all from `GenesisBookInv` +
    `GeneralizedWindDownBook`, including BOTH drained open winners AND untouched flat `posPnl > 0`
    claimants, with ZERO `hExactPnl`, `BookHeadroom`, or `ResolveHeadroom` premises. -/
theorem winddown_composed_exit_of_generalized_book {w : TypedWorld} {mk : Pubkey}
    {c : AccountDb} {d m : ChainAcct} (es : List OpenEntry) (flatJb : List Jb)
    (gb : GenesisBookInv w c) (en : WdEnv w.progId w.dexKey mk c d m)
    (book : GeneralizedWindDownBook w mk c d m es flatJb)
    (hAuth : (mktOf m).insuranceAuth ≠ Pubkey.zero ∧ (mktOf m).bufferAuth ≠ Pubkey.zero) :
    ∃ (c₂ : AccountDb) (d₂ m₂ : ChainAcct) (c₃ : AccountDb) (unpaid : List Jb)
      (c₄ : AccountDb) (d₄ m₄ : ChainAcct),
      FullDrainTrace (worldPr w) w.dexKey mk (es.map OpenEntry.toStep) c d m c₂ d₂ m₂ ∧
      (mktOf m₂).oiLong = 0 ∧ (mktOf m₂).oiShort = 0 ∧
      (mktOf m₂).rawBasisLong = 0 ∧ (mktOf m₂).rawBasisShort = 0 ∧ (mktOf m₂).activeLegs = 0 ∧
      (∀ j ∈ flatJb, c₂.accts j.key = some j.acct) ∧
      StpOp (worldPr w) IxOp.resolveMarket c₂ c₃ ∧
      (unpaid.map (·.leg.posPnl.toNat)).sum = (mktOf m₂).totalPosPnl.toNat ∧
      (unpaid.map (Jb.pay (resolvedM (mktOf m₂)))).sum ≤ (mktOf m₂).realizedPool.toNat ∧
      (unpaid.map (Jb.pay (resolvedM (mktOf m₂)))).sum ≤ (dexOf d₂).totalResidual.toNat ∧
      (∀ j ∈ flatJb, j ∈ unpaid) ∧
      StepsNOp (worldPr w) IxOp.claimResolved unpaid.length c₃ c₄ ∧
      (∀ j ∈ unpaid, ∃ f, c₄.accts j.key = some f ∧
        pflOf f = { j.hdr with capital := j.hdr.capital + UInt64.ofNat (j.pay (resolvedM (mktOf m₂))) }) ∧
      c₄.accts w.dexKey = some d₄ ∧ MarketAt w.progId w.dexKey c₄ mk m₄ ∧
      (mktOf m₄).totalPosPnl = 0 ∧ (mktOf m₄).realizedPool = 0 ∧
      GenesisBookInv w c₄ := by
  have hm : MarketAt w.progId w.dexKey c mk m := ⟨en.hm, ⟨en.om, en.sm, en.mmagic⟩, en.mdex⟩
  have hOi := oiLeRaw_of_genesisInv gb.gi hm
  let Q (c₁ : Chain) (d₁ m₁ : ChainAcct) : Prop :=
    GenesisBookInv w c₁ ∧ StepStatic (mktOf m) (mktOf m₁) ∧
    (∀ j ∈ flatJb, c₁.accts j.key = some j.acct)
  have plan : FullPlan (worldPr w) w.dexKey mk Q (es.map OpenEntry.toStep) c d m :=
    synthesize_generalized_plan es flatJb gb en book fun _ _ _ _ _ gb₁ hSt hFr _ _ _ =>
      ⟨gb₁, hSt, hFr⟩
  obtain ⟨c₂, d₂, m₂, dtr, en₂, _, ol, os, rl, rs, al, ⟨gb₂, hSt₂, hFlat₂⟩⟩ :=
    full_drain_with_slot_readback (worldPr w) (es.map OpenEntry.toStep) en hOi plan
  have hm₂ : MarketAt w.progId w.dexKey c₂ mk m₂ := ⟨en₂.hm, ⟨en₂.om, en₂.sm, en₂.mmagic⟩, en₂.mdex⟩
  have hne : w.dexKey ≠ mk := fun h => (List.nodup_cons.mp book.distinct).1 (h ▸ List.mem_cons_self ..)
  have hAuth₂ : (mktOf m₂).insuranceAuth ≠ Pubkey.zero ∧ (mktOf m₂).bufferAuth ≠ Pubkey.zero :=
    ⟨hSt₂.2.2.2.2.2.2.2.2.2.1.symm ▸ hAuth.1, hSt₂.2.2.2.2.2.2.2.2.2.2.symm ▸ hAuth.2⟩
  by_cases hPnl : (mktOf m₂).totalPosPnl = 0
  · have hZeroOk : ZeroPnlResolveOk (dexOf d₂) (mktOf m₂) :=
      Or.inl ⟨hAuth₂.1, hAuth₂.2, gb₂.pool_le_totalResidual en₂.hd hm₂,
        gb₂.ins_add_pool_lt en₂.hd hm₂, gb₂.tins_add_pool_lt en₂.hd hm₂⟩
    obtain ⟨c₃, d₃, m₃, res, en₃, done, _⟩ :=
      resolve_step_zero_pnl (worldPr w) en₂ hne ol os rl rs al hPnl hZeroOk
    obtain ⟨_, _, hM3Done, _⟩ := done
    have gb₃ := genesisBookInv_stpOp resolveMarket_nonOut gb₂ res
    have hm₃ : MarketAt w.progId w.dexKey c₃ mk m₃ :=
      ⟨en₃.hm, ⟨en₃.om, en₃.sm, (congrArg Market.magic hM3Done).trans en₂.mmagic⟩,
        (congrArg Market.dex hM3Done).trans en₂.mdex⟩
    have hFlatNil : ∀ j ∈ flatJb, j ∈ ([] : List Jb) := fun j hj => by
      have hFlatInfo := book.flatEntries j hj
      have hPos : 0 < j.leg.posPnl.toNat := hFlatInfo.2.2.2.2.2.2.2.2.2
      obtain ⟨open2, flat2, eb2⟩ := extract_book_of_genesisBookInv gb₂ en₂.hd hm₂
      have hIn2 := eb2.complete j.key j.acct ⟨hFlat₂ j hj, hFlatInfo.1.2⟩ j.idx.toNat hFlatInfo.2.1
        hFlatInfo.2.2.2.1 hFlatInfo.2.2.2.2.2.1
      rw [UInt64.ofNat_toNat] at hIn2
      have hSum2 := eb2.pnl
      rw [hPnl] at hSum2
      rcases hIn2 with hInO | hInF
      · have hLen0 : open2.length = 0 := eb2.legs.symm.trans (congrArg UInt64.toNat al)
        have hPosL : 0 < open2.length := List.length_pos_of_mem hInO
        omega
      · have hLe : j.leg.posPnl.toNat ≤ (flat2.map (·.leg.posPnl.toNat)).sum := by
          clear eb2 hSum2
          induction flat2 with
          | nil => cases hInF
          | cons a xs ih =>
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hInF with rfl | h'
            · exact Nat.le_add_right ..
            · exact Nat.le_trans (ih h') (Nat.le_add_left ..)
        exact absurd (Nat.lt_of_lt_of_le hPos (Nat.le_trans hLe (Nat.le_trans (Nat.le_add_left ..)
          (Nat.le_of_eq hSum2)))) (by decide)
    refine ⟨c₂, d₂, m₂, c₃, [], c₃, d₃, m₃, dtr, ol, os, rl, rs, al, hFlat₂, res,
      by simp [hPnl], by simp, by simp, hFlatNil, rfl, (fun _ h => by cases h),
      en₃.hd, hm₃, congrArg Market.totalPosPnl hM3Done, congrArg Market.realizedPool hM3Done, gb₃⟩
  · obtain ⟨c₃, d₃, m₃, res, en₃, rd₃, rm₃, fr₃⟩ :=
      resolve_step (worldPr w) en₂.toEnv hne en₂.winddown en₂.mdex ol os rl rs al hPnl
    have gb₃ := genesisBookInv_stpOp resolveMarket_nonOut gb₂ res
    have hm₃ : MarketAt w.progId w.dexKey c₃ mk m₃ :=
      ⟨en₃.hm, ⟨en₃.om, en₃.sm, (congrArg Market.magic rm₃).trans en₂.mmagic⟩,
        (congrArg Market.dex rm₃).trans en₂.mdex⟩
    have hRes₃ : (mktOf m₃).status = STATUS_RESOLVED := congrArg Market.status rm₃
    have hAuth₃ : 0 < (mktOf m₃).totalPosPnl.toNat →
        (mktOf m₃).insuranceAuth ≠ Pubkey.zero ∧ (mktOf m₃).bufferAuth ≠ Pubkey.zero := fun _ =>
      ⟨(congrArg Market.insuranceAuth rm₃).symm ▸ hAuth₂.1,
       (congrArg Market.bufferAuth rm₃).symm ▸ hAuth₂.2⟩
    obtain ⟨unpaid, c₄, d₄, m₄, _, hComp₃, hSum₃, hPP₃, hPR₃, clms, gb₄, _, hd₄, hm₄,
      hTp0, hPool0, hPaid₄, _⟩ :=
      resolved_drain_all_of_genesisBookInv gb₃ en₃.cdb en₃.hd hm₃ hRes₃ hAuth₃
    have hUnpaidNe : unpaid ≠ [] := fun hNil => by
      rw [hNil, List.map_nil, List.sum_nil] at hSum₃
      exact hPnl (UInt64.toNat_inj.mp ((congrArg Market.totalPosPnl rm₃).symm ▸ hSum₃.symm))
    have hFlatIn : ∀ j ∈ flatJb, j ∈ unpaid := by
      intro j hj
      have hInfo := book.flatEntries j hj
      have hnd1 := List.nodup_cons.mp book.distinct
      have hnd2 := List.nodup_cons.mp hnd1.2
      have hmem : j.key ∈ es.map (·.j.key) ++ flatJb.map Jb.key :=
        List.mem_append.mpr (Or.inr (List.mem_map_of_mem hj))
      have hneD : j.key ≠ w.dexKey := fun h => hnd1.1 (List.mem_cons_of_mem _ (h ▸ hmem))
      have hneM : j.key ≠ mk := fun h => hnd2.1 (h ▸ hmem)
      have hHp₃ : PortfolioAt w.progId w.dexKey c₃ j.key j.acct :=
        ⟨(fr₃ j.key hneD hneM).trans (hFlat₂ j hj), hInfo.1.2⟩
      have hIn := hComp₃ j.key j.acct hHp₃ j.idx.toNat hInfo.2.1
        hInfo.2.2.2.1 hInfo.2.2.2.2.2.1
      rwa [UInt64.ofNat_toNat] at hIn
    have hM3Eq : mktOf m₃ = resolvedM (mktOf m₂) := rm₃
    have hD3Eq : dexOf d₃ = dexOf d₂ := rd₃
    rw [hM3Eq] at hSum₃ hPP₃ hPR₃ hPaid₄
    rw [hD3Eq] at hPR₃
    exact ⟨c₂, d₂, m₂, c₃, unpaid, c₄, d₄, m₄, dtr, ol, os, rl, rs, al, hFlat₂, res,
      hSum₃, hPP₃, hPR₃, hFlatIn, clms, hPaid₄, hd₄, hm₄, hTp0, hPool0 hUnpaidNe, gb₄⟩

private theorem nonbankrupt_stepDisjoint {es : List OpenEntry}
    (hnd : (es.map (·.j.key)).Nodup)
    (hNoAux : ∀ e ∈ es, e.auxKeys = [] ∧ trailKeys e = []) : es.Pairwise StepDisjoint := by
  induction es with
  | nil => exact List.Pairwise.nil
  | cons e rest ih =>
    have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have ⟨hAuxE, _⟩ := hNoAux e (List.mem_cons_self ..)
    refine List.pairwise_cons.mpr ⟨fun e₂ he₂ => ?_,
      ih hnd' fun x hx => hNoAux x (List.mem_cons_of_mem _ hx)⟩
    have ⟨_, hTr2⟩ := hNoAux e₂ (List.mem_cons_of_mem _ he₂)
    exact ⟨fun h => hnot (by simpa [h] using List.mem_map_of_mem (f := fun x => x.j.key) he₂),
      by simp [hAuxE], fun _ hk => by simp [hTr2] at hk⟩

/-- Genesis-to-exit wind-down theorem for ANY non-bankrupt wind-down market (including arbitrary
    open legs AND arbitrary flat `posPnl > 0` winners!): constructs the complete open + flat book
    directly from `CleanGenesis + InitDexStep + VaultScopedTrace` with ZERO `es`, `hBook`,
    `hExactPnl`, `BookHeadroom`, or `ResolveHeadroom` caller premises. -/
theorem winddown_nonbankrupt_exit_from_genesis (w : TypedWorld) {c0 c1 cN : AccountDb}
    {signers : List Pubkey} {mintKey payer mk : Pubkey} {m : ChainAcct}
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (initStep : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1)
    {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace)
    (hcdb : ChainDataBounded cN) (hm : MarketAt w.progId w.dexKey cN mk m)
    (hwd : (mktOf m).status = STATUS_WINDDOWN)
    (hAuth : (mktOf m).insuranceAuth ≠ Pubkey.zero ∧ (mktOf m).bufferAuth ≠ Pubkey.zero)
    (hRMF : ∀ pk p, PortfolioAt w.progId w.dexKey cN pk p → ∀ idx < 8,
      (legOf p idx).active ≠ 0 → (legOf p idx).market = mk → (legOf p idx).side ≠ SIDE_FLAT →
      RawMarginFits (legOf p idx) (mktOf m) (pflOf p))
    (hNoBankrupt : ∀ pk p, PortfolioAt w.progId w.dexKey cN pk p → ∀ idx < 8,
      (legOf p idx).active ≠ 0 → (legOf p idx).market = mk → (legOf p idx).side ≠ SIDE_FLAT →
      kSideOf (legOf p idx) (mktOf m) < (legOf p idx).entryK →
      shortfallOf (legOf p idx) (mktOf m) (pflOf p) = 0) :
    ∃ (d : ChainAcct) (openJb flatJb : List Jb) (ds : List FullDrainStep)
      (c₂ : AccountDb) (d₂ m₂ : ChainAcct) (c₃ : AccountDb) (unpaid : List Jb)
      (c₄ : AccountDb) (d₄ m₄ : ChainAcct),
      cN.accts w.dexKey = some d ∧
      ExtractedBook w mk cN m openJb flatJb ∧
      OiLeRawMkt (mktOf m) ∧ RawOi (mktOf m) ∧
      FullDrainTrace (worldPr w) w.dexKey mk ds cN d m c₂ d₂ m₂ ∧
      (mktOf m₂).oiLong = 0 ∧ (mktOf m₂).oiShort = 0 ∧
      (mktOf m₂).rawBasisLong = 0 ∧ (mktOf m₂).rawBasisShort = 0 ∧ (mktOf m₂).activeLegs = 0 ∧
      (∀ j ∈ flatJb, c₂.accts j.key = some j.acct) ∧
      StpOp (worldPr w) IxOp.resolveMarket c₂ c₃ ∧
      (unpaid.map (·.leg.posPnl.toNat)).sum = (mktOf m₂).totalPosPnl.toNat ∧
      (unpaid.map (Jb.pay (resolvedM (mktOf m₂)))).sum ≤ (mktOf m₂).realizedPool.toNat ∧
      (unpaid.map (Jb.pay (resolvedM (mktOf m₂)))).sum ≤ (dexOf d₂).totalResidual.toNat ∧
      (∀ j ∈ flatJb, j ∈ unpaid) ∧
      StepsNOp (worldPr w) IxOp.claimResolved unpaid.length c₃ c₄ ∧
      (∀ j ∈ unpaid, ∃ f, c₄.accts j.key = some f ∧
        pflOf f = { j.hdr with capital := j.hdr.capital + UInt64.ofNat (j.pay (resolvedM (mktOf m₂))) }) ∧
      c₄.accts w.dexKey = some d₄ ∧ MarketAt w.progId w.dexKey c₄ mk m₄ ∧
      (mktOf m₄).totalPosPnl = 0 ∧ (mktOf m₄).realizedPool = 0 ∧
      ∃ tr' : w.AgaveTrace c1 c₄, VaultScopedTrace w tr' := by
  have gb := genesisBookInv_from_genesis w genesis initStep scope
  obtain ⟨d, hd, en⟩ := wdEnv_of_genesisInv gb.gi hcdb hm hwd
  have hOi := oiLeRaw_of_genesisInv gb.gi hm
  obtain ⟨openJb, flatJb, eb⟩ := extract_book_of_genesisBookInv gb hd hm
  let classify (j : Jb) : OpenEntry :=
    if j.leg.entryK ≤ kSideOf j.leg (mktOf m) then
      if (if j.leg.side = SIDE_LONG then (mktOf m).oiLong else (mktOf m).oiShort) = 0
      then .deadPostAdl j else .notLosing j
    else .solventLoss j
  let es := openJb.map classify
  have hJ : ∀ j, (classify j).j = j := fun j => by
    unfold classify
    split
    · generalize (if j.leg.side = SIDE_LONG then (mktOf m).oiLong else (mktOf m).oiShort) = oi
      split
      · rfl
      · rfl
    · rfl
  have hMapJ : es.map (·.j.key) = openJb.map Jb.key := by
    rw [List.map_map]
    exact List.map_congr_left fun j _ => congrArg Jb.key (hJ j)
  have hNoAux : ∀ e ∈ es, e.auxKeys = [] ∧ trailKeys e = [] := fun e he => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
    unfold classify
    split
    · generalize (if j.leg.side = SIDE_LONG then (mktOf m).oiLong else (mktOf m).oiShort) = oi
      split
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  have hndOpen : (es.map (·.j.key)).Nodup := by
    have hnd1 := List.nodup_cons.mp (hMapJ ▸ eb.distinct)
    have hnd2 := List.nodup_cons.mp hnd1.2
    exact (List.nodup_append.mp hnd2.2).1
  have hBook : GeneralizedWindDownBook w mk cN d m es flatJb := by
    refine ⟨hMapJ ▸ eb.distinct, nonbankrupt_stepDisjoint hndOpen hNoAux, ?_, ?_, ?_, ?_, ?_, eb.flatOk⟩
    · rw [eb.rawL, sumLong, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun j _ => by simp [hJ j])
    · rw [eb.rawS, sumShort, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun j _ => by simp [hJ j])
    · rw [eb.legs, List.length_map]
    · rw [← eb.pnl, sumPosPnl, List.map_map]
      have hEq : (openJb.map fun j => (classify j).j.leg.posPnl.toNat).sum =
          (openJb.map (·.leg.posPnl.toNat)).sum :=
        congrArg List.sum (List.map_congr_left fun j _ => by simp [hJ j])
      change (openJb.map fun j => (classify j).j.leg.posPnl.toNat).sum ≤ _
      rw [hEq]
      exact Nat.le_add_right ..
    · intro e he
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
      obtain ⟨hp, hilt, hfirst, hact, hmid, hmk, hnf, hpos⟩ := eb.openOk j hj
      have hrmf := hRMF j.key j.acct hp j.idx.toNat hilt hact hmk hnf
      unfold classify
      by_cases hNonL : j.leg.entryK ≤ kSideOf j.leg (mktOf m)
      · rw [ite_eq_left hNonL]
        by_cases hOi0 : (if j.leg.side = SIDE_LONG then (mktOf m).oiLong else (mktOf m).oiShort) = 0
        · rw [ite_eq_left hOi0]
          exact ⟨hp, hilt, hfirst, ⟨hact, hmid, hmk, hnf, hpos⟩, hrmf, hNonL, hOi0⟩
        · rw [ite_eq_right hOi0]
          exact ⟨hp, hilt, hfirst, ⟨hact, hmid, hmk, hnf, hpos⟩, hrmf, hNonL⟩
      · rw [ite_eq_right hNonL]
        have hLt : kSideOf j.leg (mktOf m) < j.leg.entryK := UInt64.lt_iff_toNat_lt.mpr (by
          have hNot : ¬ (j.leg.entryK.toNat ≤ (kSideOf j.leg (mktOf m)).toNat) :=
            fun h => hNonL (UInt64.le_iff_toNat_le.mpr h)
          omega)
        have hSf0 := hNoBankrupt j.key j.acct hp j.idx.toNat hilt hact hmk hnf hLt
        exact ⟨hp, hilt, hfirst, ⟨hact, hmid, hmk, hnf, hpos⟩, hrmf, hLt, hSf0⟩
  obtain ⟨c₂, d₂, m₂, c₃, unpaid, c₄, d₄, m₄, dtr, ol, os, rl, rs, al, hFlat₂, res,
    hSum, hPP, hPR, hFlatIn, clms, hPaid, hd₄, hm₄, hTp0, hPool0, _⟩ :=
    winddown_composed_exit_of_generalized_book es flatJb gb en hBook hAuth
  obtain ⟨tr₁, sc₁⟩ := fullDrainTrace_extend_vaultScopedTrace w scope dtr
  obtain ⟨tr₂, sc₂⟩ := stpOp_extend_vaultScopedTrace w resolveMarket_nonOut sc₁ res
  obtain ⟨tr₃, sc₃⟩ := stepsNOp_extend_vaultScopedTrace w claimResolved_nonOut sc₂ clms
  exact ⟨d, openJb, flatJb, es.map OpenEntry.toStep, c₂, d₂, m₂, c₃, unpaid, c₄, d₄, m₄, hd, eb,
    hOi, hOi.toRawOi, dtr, ol, os, rl, rs, al, hFlat₂, res, hSum, hPP, hPR, hFlatIn, clms,
    hPaid, hd₄, hm₄, hTp0, hPool0, tr₃, sc₃⟩

#print axioms winddown_composed_exit_of_generalized_book
#print axioms winddown_nonbankrupt_exit_from_genesis

end Percolator.Verify.TypedWindDownGenesisBook

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownGenesisBook."
