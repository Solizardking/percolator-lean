import Percolator.Verify.TypedIncDispatchStep

/-!
# Compiled `IncentivesModule.dispatch` Projections onto `ClaimTrace` and `TargetClaimTrace`

Projects real compiled Agave traces of `IncentivesModule.dispatch` (all 9 opcodes, authentic
`defaultCpiHandler` SPL `MintTo` CPI) directly by induction on the executed trace onto:
- `AbstractIncentivesSpecs.TargetClaimTrace` parameterized by the tracked pools' actual on-chain
  `epochMintCap` (no universal quantification over unrelated chains), and
- `AbstractIncentivesSpecs.ClaimTrace` parameterized by the tracked epoch pools on the final state
  (no contradictory universal `hEpochClaim` over unrelated chains/steps).
-/

namespace Percolator.Verify.TypedIncSafetyTrace

open LeanSVM LeanSVM.CPI LeanSVM.Verify.MathSpecs
open LeanSVM.Verify (Chain Pubkey ChainAcct commitTx)
open Percolator Percolator.IncentivesModule
open Percolator.Verify.AbstractGovernanceSpecs (sumTo)
open Percolator.Verify.AbstractIncentivesSpecs
open Percolator.Verify.TypedGovSafetyDefs
open Percolator.Verify.TypedIncSafetyDefs
open Percolator.Verify.TypedIncDispatchStep

private theorem pubkeyToNat_natToPubkey' {x : Nat} (hlt : x < 2 ^ 256) :
    pubkeyToNat (natToPubkey x) = x := by
  unfold pubkeyToNat natToPubkey
  have hMod : ∀ y : Nat, (UInt64.ofNat (y % 2 ^ 64)).toNat = y % 2 ^ 64 := fun y => by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  rw [hMod, hMod, hMod, hMod]
  omega

/-- Finite pool-key ledger view indexed by `pubkeyToNat` for `TargetClaimTrace` projection. -/
def pubkeyLedgerMap (cfg : IncCfg) (c : Chain) (poolKeys : List Pubkey) (u : Nat) : Nat :=
  if u < 2 ^ 256 ∧ natToPubkey u ∈ poolKeys then livePoolMinted cfg c (natToPubkey u) else 0

/-- Exact on-chain `epochMintCap` map for `poolKeys` at chain state `c`. -/
def poolCapMap (cfg : IncCfg) (c : Chain) (poolKeys : List Pubkey) (u : Nat) : Nat :=
  if u < 2 ^ 256 ∧ natToPubkey u ∈ poolKeys then
    if (c.acctOrEmpty (natToPubkey u)).owner = cfg.incProg ∧
        (c.acctOrEmpty (natToPubkey u)).data.size = 104 ∧
        (incPoolRecord c (natToPubkey u)).magic = INC_POOL_MAGIC ∧
        (incPoolRecord c (natToPubkey u)).cfg = cfg.cfgKey then
      (incPoolRecord c (natToPubkey u)).epochMintCap.toNat
    else 0
  else 0

private theorem incPoolFrozen_trans {cfg : IncCfg} {c1 c2 c3 : Chain}
    (h12 : IncPoolFrozen cfg c1 c2) (h23 : IncPoolFrozen cfg c2 c3) :
    IncPoolFrozen cfg c1 c3 := fun k hL1 => by
  obtain ⟨hL2, hE12, hC12⟩ := h12 k hL1
  obtain ⟨hL3, hE23, hC23⟩ := h23 k hL2
  exact ⟨hL3, hE23.trans hE12, hC23.trans hC12⟩

private theorem proj_target_aux {cfg : IncCfg} {c0 c : Chain} (hWf : cfg.WellFormed)
    (poolKeys : List Pubkey) (cap : Nat → Nat) (hTr : CompiledIncTrace cfg c0 c) :
    ∀ (cEnd : Chain), IncPoolFrozen cfg c cEnd →
      (∀ k ∈ poolKeys, IncPoolLive cfg k cEnd →
        (incPoolRecord cEnd k).epochMintCap.toNat ≤ cap (pubkeyToNat k)) →
      ∃ subCum : Nat,
        TargetClaimTrace (poolKeys.map pubkeyToNat) cap (pubkeyLedgerMap cfg c poolKeys) subCum ∧
        subCum ≤ (splMintSupply c cfg.mintKey).toNat - (splMintSupply c0 cfg.mintKey).toNat := by
  induction hTr with
  | genesis hG =>
    intro cEnd _ _
    refine ⟨0, ?_, Nat.zero_le _⟩
    have hZ : pubkeyLedgerMap cfg c0 poolKeys = fun _ => 0 := by
      funext u
      unfold pubkeyLedgerMap
      split
      · exact hG.zeroMinted _
      · rfl
    rw [hZ]
    exact .nil
  | @step c1 c2 hPre hSt ih =>
    intro cEnd hFroz2 hCapEnd
    obtain ⟨hC1, hPS1, hSup1⟩ := compiled_inc_trace_mint_cap_and_supply hWf hPre
    obtain ⟨-, -, hFroz12, hDelta⟩ := step_preserves_state hWf hC1 hPS1 hSt
    have hFroz1 := incPoolFrozen_trans hFroz12 hFroz2
    obtain ⟨sub, hTCT, hLe⟩ := ih cEnd hFroz1 hCapEnd
    rcases hDelta with ⟨hSupEq, hAll⟩ | ⟨pKey, delta, hLive1, hAdd, hSup, hUpd, hOther⟩
    · have hLed : pubkeyLedgerMap cfg c2 poolKeys = pubkeyLedgerMap cfg c1 poolKeys := by
        funext u
        unfold pubkeyLedgerMap
        split
        · exact hAll _
        · rfl
      rw [hLed, hSupEq]
      exact ⟨sub, hTCT, hLe⟩
    · by_cases hMem : pKey ∈ poolKeys
      · obtain ⟨hLiveEnd, -, hCapEq⟩ := hFroz1 pKey hLive1
        have hCapP := hCapEnd pKey hMem hLiveEnd
        rw [hCapEq] at hCapP
        have hLiveM : livePoolMinted cfg c1 pKey = (incPoolRecord c1 pKey).totalMinted.toNat := by
          simp only [livePoolMinted, hLive1.ownerProg, hLive1.size, hLive1.magic, hLive1.cfgMatch,
            and_self, ↓reduceIte]
        have hIn : pubkeyToNat pKey ∈ poolKeys.map pubkeyToNat := List.mem_map_of_mem hMem
        have hBdP : pubkeyLedgerMap cfg c1 poolKeys (pubkeyToNat pKey) + delta ≤ cap (pubkeyToNat pKey) := by
          simp only [pubkeyLedgerMap, pubkeyToNat_lt, natToPubkey_pubkeyToNat, hMem, and_self,
            ↓reduceIte, hLiveM]
          omega
        have hNext := hTCT.claim (pubkeyToNat pKey) delta hIn hBdP
        have hLed : pubkeyLedgerMap cfg c2 poolKeys =
            (fun u => if u = pubkeyToNat pKey then
              pubkeyLedgerMap cfg c1 poolKeys (pubkeyToNat pKey) + delta
              else pubkeyLedgerMap cfg c1 poolKeys u) := by
          funext u
          by_cases hu : u = pubkeyToNat pKey
          · subst hu
            simp only [pubkeyLedgerMap, pubkeyToNat_lt, natToPubkey_pubkeyToNat, hMem,
              and_self, ↓reduceIte, hUpd]
          · rw [ite_eq_right hu]
            unfold pubkeyLedgerMap
            split
            · rename_i hU
              exact hOther (natToPubkey u) fun hE =>
                hu ((pubkeyToNat_natToPubkey' hU.1).symm.trans (congrArg pubkeyToNat hE))
            · rfl
        rw [hLed]
        exact ⟨sub + delta, hNext, by omega⟩
      · have hLed : pubkeyLedgerMap cfg c2 poolKeys = pubkeyLedgerMap cfg c1 poolKeys := by
          funext u
          unfold pubkeyLedgerMap
          split
          · rename_i hU
            exact hOther (natToPubkey u) fun hE => hMem (hE ▸ hU.2)
          · rfl
        rw [hLed]
        exact ⟨sub, hTCT, by omega⟩

/-- **Headline Theorem 2 (Projection of Compiled `IncentivesModule.dispatch` Trace onto `TargetClaimTrace`):**
    For ANY finite `Nodup` list of pool keys `poolKeys` and ANY cap function `cap` bounding each
    tracked pool's actual on-chain `epochMintCap` at the final state `c` (in particular,
    `poolCapMap cfg c poolKeys`), every reachable compiled trace projects directly onto
    `AbstractIncentivesSpecs.TargetClaimTrace (poolKeys.map pubkeyToNat) cap`, inheriting
    `incentives_target_claim_trace_bounded` and `incentives_target_claim_trace_exact`. -/
theorem compiled_inc_trace_projects_to_targetClaimTrace {cfg : IncCfg} {c0 c : Chain}
    (hWf : cfg.WellFormed) (poolKeys : List Pubkey) (hNd : poolKeys.Nodup) (cap : Nat → Nat)
    (hCap : ∀ k ∈ poolKeys, IncPoolLive cfg k c →
      (incPoolRecord c k).epochMintCap.toNat ≤ cap (pubkeyToNat k))
    (hTr : CompiledIncTrace cfg c0 c) :
    ∃ subCum : Nat,
      TargetClaimTrace (poolKeys.map pubkeyToNat) cap (pubkeyLedgerMap cfg c poolKeys) subCum ∧
      subCum = (poolKeys.map (livePoolMinted cfg c)).sum ∧
      subCum ≤ (splMintSupply c cfg.mintKey).toNat - (splMintSupply c0 cfg.mintKey).toNat ∧
      ∀ k ∈ poolKeys, livePoolMinted cfg c k ≤ cap (pubkeyToNat k) := by
  have hKeysNd : (poolKeys.map pubkeyToNat).Nodup :=
    List.Pairwise.map pubkeyToNat (fun _ _ h hEq => h (pubkeyToNat_injective hEq)) hNd
  have hSumEq : ((poolKeys.map pubkeyToNat).map (pubkeyLedgerMap cfg c poolKeys)).sum =
      (poolKeys.map (livePoolMinted cfg c)).sum := by
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun k hk => by
      simp only [Function.comp_apply, pubkeyLedgerMap, pubkeyToNat_lt, natToPubkey_pubkeyToNat,
        hk, and_self, ↓reduceIte]
  obtain ⟨subCum, hTCT, hLe⟩ :=
    proj_target_aux hWf poolKeys cap hTr c (fun _ hL => ⟨hL, rfl, rfl⟩) hCap
  have hEx := incentives_target_claim_trace_exact hKeysNd hTCT
  have hBd := incentives_target_claim_trace_bounded hTCT
  refine ⟨subCum, hTCT, hEx.trans hSumEq, hLe, fun k hk => ?_⟩
  have hK := hBd (pubkeyToNat k)
  simpa only [pubkeyLedgerMap, pubkeyToNat_lt, natToPubkey_pubkeyToNat, hk, and_self, ↓reduceIte] using hK

private theorem sumTo_zero' (n : Nat) : sumTo (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

private theorem sumTo_bump' (f : Nat → Nat) (e p n : Nat) :
    sumTo (fun x => if x = e then f e + p else f x) n = sumTo f n + if e < n then p else 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumTo, ih]
    by_cases hke : k = e
    · subst hke
      simp only [↓reduceIte, Nat.lt_irrefl, Nat.lt_add_one]
      omega
    · have hSh : e < k + 1 ↔ e < k := by omega
      simp only [hke, ↓reduceIte, hSh]
      omega

private theorem claimTrace_total_eq_sumTo {cap minted : Nat → Nat} {E total : Nat}
    (hCT : ClaimTrace cap E minted total) : total = sumTo minted E := by
  induction hCT with
  | genesis => exact (sumTo_zero' E).symm
  | claim e payout _ he _ ih => simp only [sumTo_bump', ih, he, ↓reduceIte]

private theorem proj_claim_aux {cfg : IncCfg} {c0 c : Chain} (hWf : cfg.WellFormed)
    (E : Nat) (poolOf : Nat → Pubkey)
    (hInj : ∀ e1 e2, e1 < E → e2 < E → poolOf e1 = poolOf e2 → e1 = e2)
    (hTr : CompiledIncTrace cfg c0 c) :
    ∀ (cEnd : Chain), IncPoolFrozen cfg c cEnd →
      (∀ e, e < E → IncPoolLive cfg (poolOf e) cEnd →
        (incPoolRecord cEnd (poolOf e)).epoch.toNat = e) →
      ∃ subCum : Nat,
        ClaimTrace (baseEpochMintNat cfg.initEpochMint.toNat cfg.rampStep.toNat cfg.terminalEpochMint.toNat)
          E (fun e => if e < E then livePoolMinted cfg c (poolOf e) else 0) subCum ∧
        subCum ≤ (splMintSupply c cfg.mintKey).toNat - (splMintSupply c0 cfg.mintKey).toNat := by
  induction hTr with
  | genesis hG =>
    intro cEnd _ _
    refine ⟨0, ?_, Nat.zero_le _⟩
    have hZ : (fun e => if e < E then livePoolMinted cfg c0 (poolOf e) else 0) = fun _ => 0 := by
      funext e
      split
      · exact hG.zeroMinted _
      · rfl
    rw [hZ]
    exact .genesis
  | @step c1 c2 hPre hSt ih =>
    intro cEnd hFroz2 hEpEnd
    obtain ⟨hC1, hPS1, hSup1⟩ := compiled_inc_trace_mint_cap_and_supply hWf hPre
    obtain ⟨-, -, hFroz12, hDelta⟩ := step_preserves_state hWf hC1 hPS1 hSt
    have hFroz1 := incPoolFrozen_trans hFroz12 hFroz2
    obtain ⟨sub, hCT, hLe⟩ := ih cEnd hFroz1 hEpEnd
    rcases hDelta with ⟨hSupEq, hAll⟩ | ⟨pKey, delta, hLive1, hAdd, hSup, hUpd, hOther⟩
    · have hFun : (fun e => if e < E then livePoolMinted cfg c2 (poolOf e) else 0) =
          (fun e => if e < E then livePoolMinted cfg c1 (poolOf e) else 0) := by
        funext e
        split
        · exact hAll _
        · rfl
      rw [hFun, hSupEq]
      exact ⟨sub, hCT, hLe⟩
    · by_cases hEx : ∃ e, e < E ∧ poolOf e = pKey
      · obtain ⟨e, he, hPEq⟩ := hEx
        obtain ⟨hLiveEnd, hEpEq, -⟩ := hFroz1 pKey hLive1
        have hEpE := hEpEnd e he (hPEq.symm ▸ hLiveEnd)
        rw [hPEq, hEpEq] at hEpE
        have hCapLe := (hPS1 pKey hLive1).2.1
        rw [hEpE] at hCapLe
        have hLiveM : livePoolMinted cfg c1 pKey = (incPoolRecord c1 pKey).totalMinted.toNat := by
          simp only [livePoolMinted, hLive1.ownerProg, hLive1.size, hLive1.magic, hLive1.cfgMatch,
            and_self, ↓reduceIte]
        have hBound : (if e < E then livePoolMinted cfg c1 (poolOf e) else 0) + delta ≤
            baseEpochMintNat cfg.initEpochMint.toNat cfg.rampStep.toNat cfg.terminalEpochMint.toNat e := by
          rw [ite_eq_left he, hPEq, hLiveM]
          omega
        have hStep := hCT.claim e delta he hBound
        have hFun : (fun x => if x < E then livePoolMinted cfg c2 (poolOf x) else 0) =
            (fun x => if x = e then (if e < E then livePoolMinted cfg c1 (poolOf e) else 0) + delta
              else if x < E then livePoolMinted cfg c1 (poolOf x) else 0) := by
          funext x
          by_cases hxe : x = e
          · subst hxe
            rw [ite_eq_left rfl, ite_eq_left he, ite_eq_left he, hPEq, hUpd]
          · rw [ite_eq_right hxe]
            by_cases hxE : x < E
            · rw [ite_eq_left hxE, ite_eq_left hxE]
              exact hOther (poolOf x) fun hEq => hxe (hInj x e hxE he (hEq.trans hPEq.symm))
            · rw [ite_eq_right hxE, ite_eq_right hxE]
        rw [hFun]
        exact ⟨sub + delta, hStep, by omega⟩
      · have hFun : (fun x => if x < E then livePoolMinted cfg c2 (poolOf x) else 0) =
            (fun x => if x < E then livePoolMinted cfg c1 (poolOf x) else 0) := by
          funext x
          by_cases hxE : x < E
          · rw [ite_eq_left hxE, ite_eq_left hxE]
            exact hOther (poolOf x) fun hEq => hEx ⟨x, hxE, hEq⟩
          · rw [ite_eq_right hxE, ite_eq_right hxE]
        rw [hFun]
        exact ⟨sub, hCT, by omega⟩

/-- **Headline Theorem 3 (Direct Trace Projection of Compiled `IncentivesModule.dispatch` onto `ClaimTrace`):**
    For ANY injective epoch-pool family `poolOf : Nat → Pubkey` on `e < E` whose live pools at the
    final state `c` have `epoch = e`, the compiled trace projects DIRECTLY onto
    `AbstractIncentivesSpecs.ClaimTrace` (with zero universal quantification over unrelated chains or
    steps!) and inherits `incentives_cumulative_issuance_bounded`. -/
theorem compiled_inc_trace_projects_to_claimTrace {cfg : IncCfg} {c0 c : Chain} {E : Nat}
    (hWf : cfg.WellFormed) (poolOf : Nat → Pubkey)
    (hInj : ∀ e1 e2, e1 < E → e2 < E → poolOf e1 = poolOf e2 → e1 = e2)
    (hEp : ∀ e, e < E → IncPoolLive cfg (poolOf e) c → (incPoolRecord c (poolOf e)).epoch.toNat = e)
    (hTr : CompiledIncTrace cfg c0 c) :
    let cap := baseEpochMintNat cfg.initEpochMint.toNat cfg.rampStep.toNat cfg.terminalEpochMint.toNat
    ∃ subCum : Nat,
      ClaimTrace cap E (fun e => if e < E then livePoolMinted cfg c (poolOf e) else 0) subCum ∧
      subCum = sumTo (fun e => if e < E then livePoolMinted cfg c (poolOf e) else 0) E ∧
      subCum ≤ (splMintSupply c cfg.mintKey).toNat - (splMintSupply c0 cfg.mintKey).toNat ∧
      subCum ≤ sumTo cap E ∧
      sumTo cap E ≤ E * cfg.terminalEpochMint.toNat := by
  obtain ⟨subCum, hCT, hLe⟩ := proj_claim_aux hWf E poolOf hInj hTr c (fun _ hL => ⟨hL, rfl, rfl⟩) hEp
  obtain ⟨h1, h2⟩ := incentives_cumulative_issuance_bounded (fun _ => Nat.le_refl _) hCT
  exact ⟨subCum, hCT, claimTrace_total_eq_sumTo hCT, hLe, h1, h2⟩

end Percolator.Verify.TypedIncSafetyTrace

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncSafetyTrace."
