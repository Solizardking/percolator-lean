import Percolator.Verify.TypedIncDispatchStep

/-!
# Compiled `IncentivesModule.dispatch` Projections onto `ClaimTrace` and `TargetClaimTrace`

Projects real compiled Agave traces of `IncentivesModule.dispatch` (all 9 opcodes, authentic
`defaultCpiHandler` SPL `MintTo` CPI) onto `TypedIncentivesSpecs.ClaimTrace` and
`TypedIncentivesSpecs.TargetClaimTrace`, closing the Issue `#154` Incentives model-to-trace gap.
-/

namespace Percolator.Verify.TypedIncSafetyTrace

open LeanSVM LeanSVM.CPI LeanSVM.Verify.MathSpecs
open LeanSVM.Verify (Chain Pubkey ChainAcct commitTx)
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedGovernanceSpecs (sumTo)
open Percolator.Verify.TypedIncentivesSpecs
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

private theorem livePoolMinted_eq_of_accts_eq {cfg : IncCfg} {c c' : Chain} {k : Pubkey}
    (h : c'.accts k = c.accts k) : livePoolMinted cfg c' k = livePoolMinted cfg c k := by
  have hAO : c'.acctOrEmpty k = c.acctOrEmpty k := by
    unfold Chain.acctOrEmpty
    rw [h]
  simp only [livePoolMinted, incPoolRecord, hAO]
  rfl

/-- **Headline Theorem 2 (Projection of Compiled `IncentivesModule.dispatch` Trace onto `TargetClaimTrace`):**
    For ANY finite `Nodup` list of pool keys `poolKeys` with cap bound `cap`, every reachable
    compiled trace projects onto `TypedIncentivesSpecs.TargetClaimTrace (poolKeys.map pubkeyToNat) cap`,
    inheriting `incentives_target_claim_trace_bounded` and `incentives_target_claim_trace_exact`. -/
theorem compiled_inc_trace_projects_to_targetClaimTrace {cfg : IncCfg} {c0 c : Chain} {cum : Nat}
    (poolKeys : List Pubkey) (hNd : poolKeys.Nodup) (cap : Nat → Nat)
    (hCap : ∀ k ∈ poolKeys, ∀ c', IncPoolLive cfg k c' →
      (incPoolRecord c' k).epochMintCap.toNat ≤ cap (pubkeyToNat k))
    (hTr : CompiledIncTrace cfg c0 c cum) :
    ∃ subCum : Nat,
      TargetClaimTrace (poolKeys.map pubkeyToNat) cap (pubkeyLedgerMap cfg c poolKeys) subCum ∧
      subCum = (poolKeys.map (livePoolMinted cfg c)).sum ∧
      subCum ≤ cum ∧
      ∀ k ∈ poolKeys, livePoolMinted cfg c k ≤ cap (pubkeyToNat k) := by
  have hKeysNd : (poolKeys.map pubkeyToNat).Nodup :=
    List.Pairwise.map pubkeyToNat (fun _ _ h hEq => h (pubkeyToNat_injective hEq)) hNd
  have hSumEq : ∀ c', ((poolKeys.map pubkeyToNat).map (pubkeyLedgerMap cfg c' poolKeys)).sum =
      (poolKeys.map (livePoolMinted cfg c')).sum := fun c' => by
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun k hk => by
      simp only [Function.comp_apply, pubkeyLedgerMap, pubkeyToNat_lt, natToPubkey_pubkeyToNat,
        hk, and_self, ↓reduceIte]
  have hSub : ∃ subCum : Nat,
      TargetClaimTrace (poolKeys.map pubkeyToNat) cap (pubkeyLedgerMap cfg c poolKeys) subCum ∧
      subCum ≤ cum := by
    induction hTr with
    | genesis hG =>
      refine ⟨0, ?_, Nat.le_refl 0⟩
      have hZ : pubkeyLedgerMap cfg c0 poolKeys = fun _ => 0 := by
        funext u
        unfold pubkeyLedgerMap
        split
        · exact hG.zeroMinted _
        · rfl
      rw [hZ]
      exact .nil
    | @step c1 c2 claimed? cum1 delta hPre hSt ih =>
      obtain ⟨sub, hTCT, hLe⟩ := ih
      cases hSt with
      | @incDispatch metas sg ix sPost _ _ hB hNS hUniq hDisp hClm =>
        cases claimed? with
        | none =>
          rcases hClm with ⟨rfl, -, hAll⟩
          have hLed : pubkeyLedgerMap cfg (commitTx c1 metas sg sPost) poolKeys =
              pubkeyLedgerMap cfg c1 poolKeys := by
            funext u
            unfold pubkeyLedgerMap
            split
            · exact hAll _
            · rfl
          rw [hLed]
          exact ⟨sub, hTCT, by omega⟩
        | some pKey =>
          rcases hClm with ⟨hLive, hAdd, -, hUpd, hOther⟩
          by_cases hMem : pKey ∈ poolKeys
          · have hLiveM : livePoolMinted cfg c1 pKey = (incPoolRecord c1 pKey).totalMinted.toNat := by
              simp only [livePoolMinted, hLive.ownerProg, hLive.size, hLive.magic, hLive.cfgMatch,
                and_self, ↓reduceIte]
            have hCapP := hCap pKey hMem c1 hLive
            have hIn : pubkeyToNat pKey ∈ poolKeys.map pubkeyToNat := List.mem_map_of_mem hMem
            have hBdP : pubkeyLedgerMap cfg c1 poolKeys (pubkeyToNat pKey) + delta ≤ cap (pubkeyToNat pKey) := by
              simp only [pubkeyLedgerMap, pubkeyToNat_lt, natToPubkey_pubkeyToNat, hMem, and_self,
                ↓reduceIte, hLiveM]
              omega
            have hNext := hTCT.claim (pubkeyToNat pKey) delta hIn hBdP
            have hLed : pubkeyLedgerMap cfg (commitTx c1 metas sg sPost) poolKeys =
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
          · have hLed : pubkeyLedgerMap cfg (commitTx c1 metas sg sPost) poolKeys =
                pubkeyLedgerMap cfg c1 poolKeys := by
              funext u
              unfold pubkeyLedgerMap
              split
              · rename_i hU
                exact hOther (natToPubkey u) fun hE => hMem (hE ▸ hU.2)
              · rfl
            rw [hLed]
            exact ⟨sub, hTCT, by omega⟩
      | slotTick s' _ =>
        have hLed : pubkeyLedgerMap cfg { c1 with slot := s' } poolKeys =
            pubkeyLedgerMap cfg c1 poolKeys := by
          funext u
          unfold pubkeyLedgerMap
          split
          · exact livePoolMinted_eq_of_accts_eq rfl
          · rfl
        rw [hLed]
        exact ⟨sub, hTCT, by omega⟩
      | externalNonIncTx progId _ _ hOwn _ =>
        have hLed : pubkeyLedgerMap cfg c2 poolKeys = pubkeyLedgerMap cfg c1 poolKeys := by
          funext u
          unfold pubkeyLedgerMap
          split
          · by_cases hO : (c1.acctOrEmpty (natToPubkey u)).owner = cfg.incProg ∨
                (c2.acctOrEmpty (natToPubkey u)).owner = cfg.incProg
            · exact livePoolMinted_eq_of_accts_eq (hOwn _ hO)
            · simp only [livePoolMinted]
              rw [ite_eq_right (fun h => hO (Or.inr h.1)), ite_eq_right (fun h => hO (Or.inl h.1))]
          · rfl
        rw [hLed]
        exact ⟨sub, hTCT, by omega⟩
  obtain ⟨subCum, hTCT, hLe⟩ := hSub
  have hEx := incentives_target_claim_trace_exact hKeysNd hTCT
  have hBd := incentives_target_claim_trace_bounded hTCT
  refine ⟨subCum, hTCT, hEx.trans (hSumEq c), hLe, fun k hk => ?_⟩
  have hK := hBd (pubkeyToNat k)
  simpa only [pubkeyLedgerMap, pubkeyToNat_lt, natToPubkey_pubkeyToNat, hk, and_self, ↓reduceIte] using hK

/-- **Headline Theorem 3 (Projection of Compiled `IncentivesModule.dispatch` Trace onto `ClaimTrace`):**
    When every claim step on `cfg` targets the epoch pool `poolOf e` for an epoch `e < E` with
    `epoch = e`, the compiled trace projects directly onto `TypedIncentivesSpecs.ClaimTrace`
    and inherits `incentives_cumulative_issuance_bounded`. -/
theorem compiled_inc_trace_projects_to_claimTrace {cfg : IncCfg} {c0 c : Chain} {cum E : Nat}
    (hWf : cfg.WellFormed) (poolOf : Nat → Pubkey)
    (hInj : ∀ e1 e2, e1 < E → e2 < E → poolOf e1 = poolOf e2 → e1 = e2)
    (hTr : CompiledIncTrace cfg c0 c cum)
    (hEpochClaim : ∀ (c1 c2 : Chain) (pKey : Pubkey) (d : Nat),
      CompiledIncStep cfg c1 c2 (some pKey) d →
      ∃ e, e < E ∧ poolOf e = pKey ∧ (incPoolRecord c1 pKey).epoch.toNat = e) :
    let cap := baseEpochMintNat cfg.initEpochMint.toNat cfg.rampStep.toNat cfg.terminalEpochMint.toNat
    ClaimTrace cap E (fun e => if e < E then livePoolMinted cfg c (poolOf e) else 0) cum ∧
    cum ≤ sumTo cap E ∧
    sumTo cap E ≤ E * cfg.terminalEpochMint.toNat := by
  have hCT : ClaimTrace
      (baseEpochMintNat cfg.initEpochMint.toNat cfg.rampStep.toNat cfg.terminalEpochMint.toNat) E
      (fun e => if e < E then livePoolMinted cfg c (poolOf e) else 0) cum := by
    induction hTr with
    | genesis hG =>
      have hZ : (fun e => if e < E then livePoolMinted cfg c0 (poolOf e) else 0) = fun _ => 0 := by
        funext e
        split
        · exact hG.zeroMinted _
        · rfl
      rw [hZ]
      exact .genesis
    | @step c1 c2 claimed? cum1 delta hPre hSt ih =>
      have hPreSafe := (compiled_inc_trace_mint_cap_and_supply hWf hPre).2.1
      cases hSt with
      | @incDispatch metas sg ix sPost _ _ hB hNS hUniq hDisp hClm =>
        cases claimed? with
        | none =>
          rcases hClm with ⟨rfl, -, hAll⟩
          simpa only [hAll, Nat.add_zero] using ih
        | some pKey =>
          rcases hClm with ⟨hLive, hAdd, hSup, hUpd, hOther⟩
          obtain ⟨e, he, hPEq, hEpEq⟩ :=
            hEpochClaim c1 (commitTx c1 metas sg sPost) pKey delta
              (.incDispatch hB hNS hUniq hDisp ⟨hLive, hAdd, hSup, hUpd, hOther⟩)
          have hCapLe := (hPreSafe pKey hLive).2.1
          rw [hEpEq] at hCapLe
          have hLiveM : livePoolMinted cfg c1 pKey = (incPoolRecord c1 pKey).totalMinted.toNat := by
            simp only [livePoolMinted, hLive.ownerProg, hLive.size, hLive.magic, hLive.cfgMatch,
              and_self, ↓reduceIte]
          have hBound : (if e < E then livePoolMinted cfg c1 (poolOf e) else 0) + delta ≤
              baseEpochMintNat cfg.initEpochMint.toNat cfg.rampStep.toNat cfg.terminalEpochMint.toNat e := by
            rw [ite_eq_left he, hPEq, hLiveM]
            omega
          have hStep := ih.claim e delta he hBound
          have hFun : (fun x => if x < E then livePoolMinted cfg (commitTx c1 metas sg sPost) (poolOf x) else 0) =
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
          exact hStep
      | slotTick s' _ =>
        have hFun : (fun e => if e < E then livePoolMinted cfg { c1 with slot := s' } (poolOf e) else 0) =
            (fun e => if e < E then livePoolMinted cfg c1 (poolOf e) else 0) := by
          funext e
          split
          · exact livePoolMinted_eq_of_accts_eq rfl
          · rfl
        rw [hFun, Nat.add_zero]
        exact ih
      | externalNonIncTx progId _ _ hOwn _ =>
        have hFun : (fun e => if e < E then livePoolMinted cfg c2 (poolOf e) else 0) =
            (fun e => if e < E then livePoolMinted cfg c1 (poolOf e) else 0) := by
          funext e
          split
          · by_cases hO : (c1.acctOrEmpty (poolOf e)).owner = cfg.incProg ∨
                (c2.acctOrEmpty (poolOf e)).owner = cfg.incProg
            · exact livePoolMinted_eq_of_accts_eq (hOwn _ hO)
            · simp only [livePoolMinted]
              rw [ite_eq_right (fun h => hO (Or.inr h.1)), ite_eq_right (fun h => hO (Or.inl h.1))]
          · rfl
        rw [hFun, Nat.add_zero]
        exact ih
  obtain ⟨h1, h2⟩ := incentives_cumulative_issuance_bounded (fun _ => Nat.le_refl _) hCT
  exact ⟨hCT, h1, h2⟩

/-- Any compiled `IncentivesModule.dispatch` trace with zero cumulative minted (`cum = 0`)
    keeps every pool's `livePoolMinted` at `0` and directly inhabits `TypedIncentivesSpecs.ClaimTrace`. -/
theorem compiled_inc_trace_zero_claims_projects_to_claimTrace {cfg : IncCfg} {c0 c : Chain} {E : Nat}
    (poolOf : Nat → Pubkey) (hTr : CompiledIncTrace cfg c0 c 0) :
    let cap := baseEpochMintNat cfg.initEpochMint.toNat cfg.rampStep.toNat cfg.terminalEpochMint.toNat
    ClaimTrace cap E (fun e => if e < E then livePoolMinted cfg c (poolOf e) else 0) 0 := by
  have hAllZero : ∀ {c' : Chain} {cum : Nat}, CompiledIncTrace cfg c0 c' cum → cum = 0 →
      ∀ k, livePoolMinted cfg c' k = 0 := by
    intro c' cum hT
    induction hT with
    | genesis hG => exact fun _ k => hG.zeroMinted k
    | @step c1 c2 claimed? cum1 delta _ hSt ih =>
      intro hSum k
      have hC1 : cum1 = 0 := by omega
      have hD : delta = 0 := by omega
      have ih0 := ih hC1
      cases hSt with
      | incDispatch _ _ _ _ hClm =>
        cases claimed? with
        | none => exact (hClm.2.2 k).trans (ih0 k)
        | some pKey =>
          by_cases hk : k = pKey
          · subst hk
            rw [hClm.2.2.2.1, ih0 k, hD]
          · exact (hClm.2.2.2.2 k hk).trans (ih0 k)
      | slotTick _ _ => exact (livePoolMinted_eq_of_accts_eq rfl).trans (ih0 k)
      | externalNonIncTx _ _ _ hOwn _ =>
        by_cases hO : (c1.acctOrEmpty k).owner = cfg.incProg ∨ (c2.acctOrEmpty k).owner = cfg.incProg
        · exact (livePoolMinted_eq_of_accts_eq (hOwn k hO)).trans (ih0 k)
        · simp only [livePoolMinted]
          rw [ite_eq_right fun h => hO (Or.inr h.1)]
  have hFun : (fun e => if e < E then livePoolMinted cfg c (poolOf e) else 0) = fun _ => 0 := by
    funext e
    split
    · exact hAllZero hTr rfl _
    · rfl
  rw [hFun]
  exact .genesis

end Percolator.Verify.TypedIncSafetyTrace

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncSafetyTrace."
