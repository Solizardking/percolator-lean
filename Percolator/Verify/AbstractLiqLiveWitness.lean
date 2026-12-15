/-
  Selected-target & live-breach liquidation witnesses (Issues #129 and #143):
  `positiveCapTwo_progress` (capital = 1, two deficient legs) and `live_stored_healthy_witness`.
-/
import Percolator.Verify.TypedLiqLiveSelected
import Percolator.Verify.TypedLiqPositiveFixture
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractLiqLiveWitness

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedLiqMultiLegExists Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedLiqMultiLegCover Percolator.Verify.TypedLiqMultiLegFinal
open Percolator.Verify.TypedLiqMultiLegComplete Percolator.Verify.TypedLiqSelected
open Percolator.Verify.TypedLiqPositiveFixture Percolator.Verify.TypedLiqLiveSelected

private instance (a n : Ptr) : Decidable (SpanValid a n) := by
  unfold SpanValid
  infer_instance
private instance (a n b k : Ptr) : Decidable (spansDisjoint a n b k) := by
  unfold spansDisjoint
  infer_instance
private instance (L : Leg) (M : Market) (H : PortfolioHeader) : Decidable (SyncFits L M H) := by
  unfold SyncFits
  infer_instance

private abbrev a0 : AccountView := ACC_MEM_LO + 8
private abbrev a1 : AccountView := ACC_MEM_LO + 10480
private abbrev a2 : AccountView := ACC_MEM_LO + 21280
private abbrev a3 : AccountView := ACC_MEM_LO + 32592
private abbrev a4 : AccountView := ACC_MEM_LO + 42928
private abbrev a5 : AccountView := ACC_MEM_LO + 53264
private abbrev a6 : AccountView := ACC_MEM_LO + 63600
private abbrev a7 : AccountView := ACC_MEM_LO + 73936
private abbrev pid : Ptr := ACC_MEM_LO + 84754
private abbrev ix : LeanSVM.ByteSlice := ⟨ACC_MEM_LO + 84744, 10⟩
private abbrev d : Ptr := AccountView.dataPtr a0
private abbrev m : Ptr := AccountView.dataPtr a1
private abbrev lp : Ptr := legPtrAt p0 0
private abbrev W := Op17Wall d m p0 lp

/-- Lower stored `cachedMm` (`100 -> 40`) and coherent `totalMm` (`200 -> 140`) while live shortfall stays 950. -/
def storedHealthyLive : SvmState :=
  (positiveCapTwo.writeU64 (p0 + PflOff.totalMm) 140).writeU64 (legPtrAt p0 0 + LegOff.cachedMm) 40

abbrev M0' : Market := Market.read storedHealthyLive CoverageWitness.m0
private abbrev fixState (b : Bool) : SvmState := if b then storedHealthyLive else positiveCapTwo
private def clkOf (s : SvmState) : SvmState :=
  match Core.Kernels.getClockSlot s with | .ok _ t => t | .err _ t => t

private theorem outside {a n : Ptr}
    (disj : spansDisjoint d Dex.size a n ∧ spansDisjoint m Market.size a n ∧
      spansDisjoint p0 PortfolioHeader.size a n ∧ spansDisjoint lp Leg.size a n)
    {x : Ptr} (hx : inSpan a n x) : ¬ W x := by
  intro wall
  rcases wall with hd | hm | hp | hl
  · exact not_inSpan_of_spansDisjoint disj.1 hx hd
  · exact not_inSpan_of_spansDisjoint disj.2.1 hx hm
  · exact not_inSpan_of_spansDisjoint disj.2.2.1 hx hp
  · exact not_inSpan_of_spansDisjoint disj.2.2.2 hx hl
private theorem chain {α β : Type} {f : SolanaM α} {g : α → SolanaM β}
    {s t u : SvmState} {a : α} {b : β} (run : f s = .ok a t) (next : g a t = .ok b u) :
    (f >>= g) s = .ok b u := (bind_ok_iff ..).mpr ⟨a, t, run, next⟩
private theorem skipStep {s : SvmState} {c n next result : Ptr} (hn : n ≠ 0)
    (run : AccountView.nextCursor c s = .ok next s)
    (rest : Input.skipAccounts next (n - 1) s = .ok result s) :
    Input.skipAccounts c n s = .ok result s := by
  rw [Input.skipAccounts]
  simp only [hn, ↓reduceDIte]
  exact chain run rest
private theorem mkClockMem {s : SvmState} (hRm : StackRoom s 41)
    (hClk : Core.Kernels.getClockSlot s = .ok 100 (clkOf s)) :
    MemStackOr s (clkOf s) (fun _ => False) :=
  (Percolator.Verify.TypedTradeWire3.getClockSlot_stepB hRm hClk).2.2.1.weaken hRm.2 (fun _ h => h)
private theorem mkSkip1 {s : SvmState}
    (h7 : AccountView.nextCursor a7 s = .ok (ACC_MEM_LO + 84736) s) :
    Input.skipAccounts a7 1 s = .ok (ACC_MEM_LO + 84736) s :=
  skipStep (by decide) h7 (by rw [Input.skipAccounts]
                              rfl)
private theorem mkSkip8 {s : SvmState}
    (h0 : AccountView.nextCursor a0 s = .ok a1 s) (h1 : AccountView.nextCursor a1 s = .ok a2 s)
    (h2 : AccountView.nextCursor a2 s = .ok a3 s) (h3 : AccountView.nextCursor a3 s = .ok a4 s)
    (h4 : AccountView.nextCursor a4 s = .ok a5 s) (h5 : AccountView.nextCursor a5 s = .ok a6 s)
    (h6 : AccountView.nextCursor a6 s = .ok a7 s)
    (h7 : AccountView.nextCursor a7 s = .ok (ACC_MEM_LO + 84736) s) :
    Input.skipAccounts a0 8 s = .ok (ACC_MEM_LO + 84736) s :=
  skipStep (by decide) h0 (skipStep (by decide) h1 (skipStep (by decide) h2
    (skipStep (by decide) h3 (skipStep (by decide) h4 (skipStep (by decide) h5
      (skipStep (by decide) h6 (mkSkip1 h7)))))))
private theorem coh_of_bool (b : Bool) :
    PortfolioMarginCoherent (fixState b) p0 ∧ PortfolioMarginCoherent (clkOf (fixState b)) p0 := by
  cases b
  all_goals
    refine ⟨⟨by unfold PflMmExactRead
                decide +kernel, by decide +kernel, by decide +kernel, fun j hj => ?_⟩,
      ⟨by unfold PflMmExactRead
          decide +kernel, by decide +kernel, by decide +kernel, fun j hj => ?_⟩⟩
    · rcases u64_cases8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide +kernel
    · rcases u64_cases8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide +kernel
private theorem rfl_props (b : Bool) :
    Input.numAccounts ACC_MEM_LO (fixState b) = .ok 8 (fixState b) ∧
    loadOptU8 ix.ptr ix.len 1 (fixState b) = .ok 0 (fixState b) ∧
    loadOptU64 ix.ptr ix.len 2 (fixState b) = .ok 0 (fixState b) ∧
    TypedLiqMode1.checkDMP a0 a1 a2 pid (fixState b) = .ok () (fixState b) ∧
    Market.require_dex m (AccountView.keyPtr a0) PErr.dexMismatch (fixState b) = .ok () (fixState b) ∧
    PortfolioHeader.require_dex p0 (AccountView.keyPtr a0) PErr.dexMismatch (fixState b) = .ok () (fixState b) ∧
    checkDexVaultAndMint d a4 a5 a6 (fixState b) = .ok () (fixState b) ∧
    requireKeyNe (AccountView.keyPtr a3) (AccountView.keyPtr a5)
      PErr.aliasedAccounts (fixState b) = .ok () (fixState b) ∧
    Market.get_status m (fixState b) = .ok STATUS_ACTIVE (fixState b) ∧
    Core.Kernels.getClockSlot (fixState b) = .ok 100 (clkOf (fixState b)) ∧
    checkOracleFresh m 100 (clkOf (fixState b)) = .ok () (clkOf (fixState b)) ∧
    findLegLoop p0 (Market.read (fixState b) CoverageWitness.m0).marketId 0 (clkOf (fixState b)) =
      .ok 0 (clkOf (fixState b)) ∧
    Leg.require_market lp (AccountView.keyPtr a1)
      PErr.marketMismatch (clkOf (fixState b)) = .ok () (clkOf (fixState b)) := by
  cases b
  all_goals
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
    unfold findLegLoop
    rfl

private theorem dec_props (b : Bool) :
    let s := fixState b
    let M := Market.read s CoverageWitness.m0
    let H := PortfolioHeader.read s p0
    let L := Leg.read s lp
    let D := Dex.read s d
    M.status = STATUS_ACTIVE ∧ M.magic = MAGIC_MARKET ∧
    (if (100 : UInt64) ≥ M.lastOracleSlot then 100 - M.lastOracleSlot else 0) ≤ M.maxStaleness ∧
    L.active ≠ 0 ∧ (L.side = SIDE_LONG ∨ L.side = SIDE_SHORT) ∧ 0 < L.rawBasis.toNat ∧
    0 < (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat ∧ 0 < L.cachedMm.toNat ∧
    0 < legShortfallNat H L M ∧ SyncFits L M H ∧ L.posPnl.toNat ≤ M.totalPosPnl.toNat ∧
    H.capital.toNat + L.lockedMm.toNat ≤ D.totalCapital.toNat ∧ M.buffer.toNat ≤ D.totalBuffer.toNat ∧
    M.insurance.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64 ∧
    D.totalInsurance.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64 ∧
    M.realizedPool.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64 ∧
    D.totalResidual.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64 ∧
    M.liqFeeBps.toNat ≤ BPS_DEN.toNat ∧
    L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat ∧
    M.oiLong = M.oiShort ∧ M.oiLong.toNat ≤ M.rawBasisLong.toNat ∧ M.oiShort.toNat ≤ M.rawBasisShort.toNat ∧
    1 ≤ M.activeLegs.toNat ∧
    (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64 ∧
    (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64 ∧
    s.readU8 ix.ptr = 12 := by
  cases b
  all_goals decide +kernel
private def mkMode0 (b : Bool) :
    TypedLiqMultiLegComplete.MultiLegMode0Conditions ACC_MEM_LO (fixState b) :=
  let hr := rfl_props b
  let hd := dec_props b
  let hRm : StackRoom (fixState b) 41 := by
    cases b
    all_goals exact ⟨by decide +kernel, by decide +kernel⟩
  let hRmClk : StackRoom (clkOf (fixState b)) 512 := by
    cases b
    all_goals exact ⟨by decide +kernel, by decide +kernel⟩
  let clockMem := mkClockMem hRm hr.2.2.2.2.2.2.2.2.2.1
  { dex := a0, mkt := a1, victim := a2, liqTok := a3, mint := a4, vault := a5, tokProg := a6,
    ix := ix, pid := pid, sIn := clkOf (fixState b), nAcc := 8, trailStart := a7,
    D := Dex.read (fixState b) d, M := Market.read (fixState b) CoverageWitness.m0,
    H := PortfolioHeader.read (fixState b) p0, L := Leg.read (fixState b) lp, i := 0, slot := 100,
    unpack := by
      cases b
      all_goals
        unfold Core.TradeAndLiqOps.LiquidateBaseAccs.unpack unpack7 Input.parseStrict7 Input.parse7
        exact chain (chain (chain rfl (chain rfl (chain rfl (chain rfl (chain rfl (chain rfl
          (chain rfl (chain rfl (chain rfl (chain (mkSkip1 rfl) rfl)))))))))) rfl) rfl,
    num := hr.1, mode := hr.2.1, qty := hr.2.2.1, checks := hr.2.2.2.1, marketDex := hr.2.2.2.2.1,
    victimDex := hr.2.2.2.2.2.1, vaultMint := hr.2.2.2.2.2.2.1, distinct := hr.2.2.2.2.2.2.2.1,
    statusRead := hr.2.2.2.2.2.2.2.2.1, clock := hr.2.2.2.2.2.2.2.2.2.1,
    oracle := hr.2.2.2.2.2.2.2.2.2.2.1, scan := hr.2.2.2.2.2.2.2.2.2.2.2.1,
    marketKey := hr.2.2.2.2.2.2.2.2.2.2.2.2,
    frame := ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, idx := by decide,
    reads := ⟨Dex.read_eq_of_memStackOr (by decide) clockMem (by simp),
      Market.read_eq_of_memStackOr (by decide) clockMem (by simp),
      PortfolioHeader.read_eq_of_memStackOr (by decide) clockMem (by simp),
      Leg.read_eq_of_memStackOr (by decide) clockMem (by simp), MemStackOr.refl _ _⟩,
    room := hRmClk,
    trailRun := fun _ hu => nextCursor_congr hu (by decide) (by decide) (fun _ hx => outside (by decide) hx)
      (by cases b
          all_goals rfl),
    pubkeys := fun u hu => by
      rw [hu.readPubkey_disjoint (p := AccountView.ownerPtr a1) (by decide) (fun _ hx => outside (by decide) hx),
        hu.readPubkey_disjoint (p := pid) (by decide) (fun _ hx => outside (by decide) hx),
        hu.readU64_disjoint (p := a1 + ABI.accDataLenOffset) (by decide) (fun _ hx => outside (by decide) hx),
        hu.readPubkey_disjoint (p := AccountView.keyPtr a1) (by decide) (fun _ hx => outside (by decide) hx)]
      cases b
      all_goals decide +kernel,
    nonzero := by decide,
    mktHdr := fun _ hx => by
      rcases hx with hx | hx | hx | hx
      all_goals exact outside (by decide) hx,
    mktHdrValid := ⟨by decide, by decide, by decide, by decide⟩,
    activeMarket := hd.1, magic := hd.2.1, fresh := hd.2.2.1, activeLeg := hd.2.2.2.1, openLeg := hd.2.2.2.2.1,
    risk := hd.2.2.2.2.2.1, liveOi := hd.2.2.2.2.2.2.1, coherent := (coh_of_bool b).2,
    cachedPositive := hd.2.2.2.2.2.2.2.1, shortfall := hd.2.2.2.2.2.2.2.2.1, fits := hd.2.2.2.2.2.2.2.2.2.1,
    totPnl := hd.2.2.2.2.2.2.2.2.2.2.1, capDex := hd.2.2.2.2.2.2.2.2.2.2.2.1, bufDex := hd.2.2.2.2.2.2.2.2.2.2.2.2.1,
    insMktFit := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1, insDexFit := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    realMktFit := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, resDexFit := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    feeLe := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, rawFits := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    balOi := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, oiLongLe := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    oiShortLe := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    count := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    mm := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    im := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    siblings := fun j hj ne ha _ => by
      by_cases eq : j = 1
      · subst j
        cases b
        all_goals
          refine ⟨a7, by decide, Or.inr ⟨by decide, by decide +kernel, by decide, ?_, ?_, ?_⟩,
            by decide, by decide, by decide, by decide, by decide +kernel,
            ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by decide +kernel⟩
          · unfold findMktInTrailLoop
            rfl
          · exact ⟨by decide, by decide, fun _ hx => outside (by decide) hx, ⟨ACC_MEM_LO + 84736, rfl, trivial⟩⟩
          · intro x hx
            rcases hx with hx | hx | hx | hx
            all_goals exact outside (by decide) hx
          all_goals decide +kernel
      · have inactive : (Leg.read (clkOf (fixState b)) (legPtrAt p0 j)).active = 0 := by
          cases b
          all_goals
            rcases u64_cases8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact (ne rfl).elim
            · exact (eq rfl).elim
            all_goals decide +kernel
        exact (ha inactive).elim,
    parse := by
      cases b
      all_goals
        unfold Input.parseIxOnly
        exact chain rfl (chain (mkSkip8 rfl rfl rfl rfl rfl rfl rfl rfl) rfl),
    ixLen := by decide, opcode := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }

def positiveCapTwo_mode0 : TypedLiqMultiLegComplete.MultiLegMode0Conditions ACC_MEM_LO positiveCapTwo :=
  mkMode0 false
theorem positiveCapTwo_resources : CompleteResourcesSelected ACC_MEM_LO positiveCapTwo positiveCapTwo p0 0 M0
    (PortfolioHeader.read positiveCapTwo p0) (Leg.read positiveCapTwo (legPtrAt p0 0)) where
  mode0 _ := ⟨positiveCapTwo_mode0, by decide +kernel, rfl, rfl, rfl, rfl, rfl⟩
  mode1 _ := by
    have := positiveCapTwo_balances.2.2.2.2.2.2
    omega
  targetMtm _ := by
    have := positiveCapTwo_balances.2.2.2.2.2.2
    omega
theorem positiveCapTwo_progress : Progress ACC_MEM_LO positiveCapTwo positiveCapTwo p0 0 M0 :=
  liquidate_selected positiveCapTwo_coherent (by decide)
    positiveCapTwo_two_underfunded.2.2.2.2.2.1 positiveCapTwo_resources

theorem storedHealthyLive_not_underfunded :
    ¬ Underfunded storedHealthyLive p0 0 ∧
    (Leg.read storedHealthyLive (legPtrAt p0 0)).cachedMm.toNat ≤
      (PortfolioHeader.read storedHealthyLive p0).capital.toNat +
      (Leg.read storedHealthyLive (legPtrAt p0 0)).lockedMm.toNat +
      (Leg.read storedHealthyLive (legPtrAt p0 0)).posPnl.toNat ∧
    legShortfallNat (PortfolioHeader.read storedHealthyLive p0)
      (Leg.read storedHealthyLive (legPtrAt p0 0)) M0' = 950 := by
  unfold Underfunded
  decide +kernel

theorem storedHealthyLive_target : LiveTarget storedHealthyLive p0 0 M0' where
  coherent := (coh_of_bool true).1
  idx := by decide
  openLeg := by decide +kernel
  cachedPositive := by decide +kernel
  breach := Or.inl (by decide +kernel)

def storedHealthyLive_mode0 :
    TypedLiqMultiLegComplete.MultiLegMode0Conditions ACC_MEM_LO storedHealthyLive :=
  mkMode0 true
theorem storedHealthyLive_resources :
    LiveSelectedResources ACC_MEM_LO storedHealthyLive storedHealthyLive p0 0 M0'
      (PortfolioHeader.read storedHealthyLive p0) (Leg.read storedHealthyLive (legPtrAt p0 0)) where
  mode0 _ := ⟨storedHealthyLive_mode0, by decide +kernel, rfl, rfl, rfl, rfl, rfl⟩
  mode1 _ := by
    have := storedHealthyLive_not_underfunded.2.2
    omega
theorem live_stored_healthy_witness :
    ¬ Underfunded storedHealthyLive p0 0 ∧
    (Leg.read storedHealthyLive (legPtrAt p0 0)).cachedMm.toNat ≤
      (PortfolioHeader.read storedHealthyLive p0).capital.toNat +
      (Leg.read storedHealthyLive (legPtrAt p0 0)).lockedMm.toNat +
      (Leg.read storedHealthyLive (legPtrAt p0 0)).posPnl.toNat ∧
    Progress ACC_MEM_LO storedHealthyLive storedHealthyLive p0 0 M0' :=
  ⟨storedHealthyLive_not_underfunded.1, storedHealthyLive_not_underfunded.2.1,
    liquidate_selected_live storedHealthyLive_target storedHealthyLive_resources⟩

end Percolator.Verify.AbstractLiqLiveWitness
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqLiveWitness."
