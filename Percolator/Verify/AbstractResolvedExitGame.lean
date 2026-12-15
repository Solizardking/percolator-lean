import Percolator.Verify.AbstractResolvedExitGameBase

/-!
Op 17 (`ClaimResolved`) instantiation of `ExitGame` and concrete outcome completeness (Issue #193).
Embeds every admissible `Core.dispatch` runtime outcome (`ConcreteDispatchOutcome`) into
`ResolvedResult`, proves the 7-field `ExitGame.Contract` (`≤ 1` attempt, survival under rival claims,
stale refusal via `Core.dispatch`), and gives exact credited capital lower bounds.
-/

namespace Percolator.Verify.AbstractResolvedExitGame

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels.Specs
open TypedChainComposition TypedChainSums TypedWindDownAndLiveness TypedOutageExit
open TypedWindDownComplete TypedWindDownPlan TypedWindDownReachableAux
open AbstractWindDownBookBase AbstractWindDownBookTrace AbstractWindDownClaimInv
open AbstractExitGame AbstractResolvedExitStep AbstractResolvedExitGameBase

export AbstractResolvedExitGameBase (ResolvedState ResolvedObs ResolvedCmd hasActiveMarketLeg
  observeAlice chooseAlice aliceCredited ResolvedInv ResolvedEnvStep ResolvedResult
  ConcreteDispatchOutcome resolvedGame alice_false_of_live activeLeg_obs_of_mem
  resolvedStep_preserves_inv resolvedEnvStep_preserves_inv resolvedEnvStar_preserves)

private theorem alice_cmd_of_live {w : TypedWorld} {mk : Pubkey} {M₀ : Market} {alice : Jb}
    {s : ResolvedState w mk M₀ alice} (hInv : ResolvedInv w mk M₀ alice s) (hLive : ¬ s.alicePaid = true) :
    s.alicePaid = false ∧ chooseAlice (observeAlice s) = .claim w.dexKey mk alice.key op17Ix := by
  have hNF := alice_false_of_live hLive
  have hObs := activeLeg_obs_of_mem hInv (hInv.unpaid hNF)
  refine ⟨hNF, ?_⟩
  dsimp only [chooseAlice]
  rw [hObs]
  rfl

/-- Any discharged `ResolvedInv` state refuses replayed `Core.dispatch` Op 17 packets. -/
theorem stale_rejects_of_paid {w : TypedWorld} {mk : Pubkey} {M₀ : Market} {alice : Jb}
    {t : ResolvedState w mk M₀ alice} (hInvT : ResolvedInv w mk M₀ alice t) (htPaid : t.alicePaid = true) :
    ∀ svmPost, Core.dispatch ACC_MEM_LO
      (serializeTx t.c (op17Metas w.dexKey mk alice.key) [] op17Ix w.progId) ≠ .ok () svmPost := by
  obtain ⟨fa, _, hpf, _, hNoLeg, _⟩ := hInvT.paid htPaid
  have hB : AgaveTxBounds t.c (op17Metas w.dexKey mk alice.key) [] op17Ix :=
    bounds_of_cdb _ _ _ hInvT.cdb (by simp [op17Metas]) (by decide)
  obtain ⟨_, _, _, _, _, hMkt⟩ := hInvT.gb.book.2.2
  obtain ⟨_, _, hBi, _, _, _, _⟩ := hMkt mk t.m hInvT.hm
  have hNoMid : ∀ i < 8, (legOf fa i).active ≠ 0 → (legOf fa i).marketId ≠ (mktOf t.m).marketId :=
    fun i hi hAct hMid => hNoLeg i hi hAct ((hBi alice.key fa hpf i hi hAct).mpr hMid)
  exact fun _ => op17_stale_rejects_dispatch hInvT.hm hpf hNoMid hB

/-- **Outcome completeness**: every concrete runtime outcome from `Core.dispatch` (`.ok` with
    `ResolvedStepWitness` or `.err` with unchanged state) or `noop` embeds into `ResolvedResult`,
    deriving `t.alicePaid = false` for `.ok` and `t.alicePaid = true` for `.err` from `ResolvedInv`. -/
theorem concreteDispatchOutcome_implies_resolvedResult {w : TypedWorld} {mk : Pubkey} {M₀ : Market}
    {alice : Jb} {txFee : Nat} {t u : ResolvedState w mk M₀ alice} {a : ResolvedCmd} {fee : Nat}
    (hInv : ResolvedInv w mk M₀ alice t)
    (hOut : ConcreteDispatchOutcome w mk M₀ alice txFee t a u fee) :
    ResolvedResult w mk M₀ alice txFee t a u fee := by
  cases hOut with
  | @dispatchOk f' svmPost rest _ _ hDisp hPerm hw hRest hPaid hFee =>
    have htF : t.alicePaid = false := by
      cases hP : t.alicePaid
      · rfl
      · exact absurd hDisp (stale_rejects_of_paid hInv hP svmPost)
    exact Or.inl ⟨htF, rfl, f', svmPost, hRest ▸ hPerm, hRest ▸ hw, hPaid, hFee⟩
  | @dispatchErr err svmPost _ hErr hFee =>
    have htT : t.alicePaid = true := by
      cases hP : t.alicePaid
      · obtain ⟨_, _, _, _, _, svmOk, _, hwOk⟩ :=
          resolved_claim_step_of_mem hInv.gb hInv.cdb hInv.hd hInv.hm hInv.res hInv.nodup hInv.ok hInv.sumPnl
            (hInv.unpaid hP)
        rw [hwOk.dispatch] at hErr
        cases hErr
      · rfl
    refine Or.inr (Or.inl ⟨htT, rfl, fun svmPost hOk => ?_, rfl, hFee⟩)
    rw [hErr] at hOk
    cases hOk
  | noop hPaid => exact Or.inr (Or.inr ⟨hPaid, rfl, rfl, rfl⟩)

/-- **Op 17 `ExitGame` Contract**: Alice's observation-based strategy satisfies all 7 contract
    obligations under arbitrary rival `ClaimResolved` interleavings. -/
theorem resolvedContract (w : TypedWorld) (mk : Pubkey) (M₀ : Market) (alice : Jb) (txFee : Nat) :
    Contract (resolvedGame w mk M₀ alice txFee) where
  zero := fun s _ hRank => by
    dsimp only [resolvedGame] at hRank ⊢
    cases hs : s.alicePaid
    · simp [hs] at hRank
    · rfl
  available := fun s hInv hLive => alice_cmd_of_live hInv hLive
  quiet := fun s _ => envStar_refl s
  closed := fun _ _ hInv hEnv => resolvedEnvStar_preserves hInv hEnv
  sticky := fun _ _ hInv hGoal hEnv => (envStar_preserves_under
    (fun a b hI (hSt : ResolvedEnvStep w mk M₀ alice a b) => resolvedEnvStep_preserves_inv hI hSt)
    (fun a b _ hG (hSt : ResolvedEnvStep w mk M₀ alice a b) => by
      obtain ⟨j, _, _, _, _, _, hA⟩ := hSt
      dsimp only [resolvedGame] at hG ⊢
      have hb : b.alicePaid = (a.alicePaid || decide (j.key = alice.key)) := hA
      rw [hb, hG]
      rfl)
    hInv hGoal hEnv).2
  decision := fun s t hInv hLive hEnv => by
    obtain ⟨_, hCmd⟩ := alice_cmd_of_live hInv hLive
    have hInvT := resolvedEnvStar_preserves hInv hEnv
    by_cases htPaid : t.alicePaid = true
    · exact ⟨t, txFee, .mk (Or.inr (Or.inl ⟨htPaid, hCmd, stale_rejects_of_paid hInvT htPaid, rfl, Nat.le_refl _⟩))⟩
    · have htF := alice_false_of_live htPaid
      obtain ⟨rest, c', d', m', f', svmPost, hPerm, hw⟩ :=
        resolved_claim_step_of_mem hInvT.gb hInvT.cdb hInvT.hd hInvT.hm hInvT.res hInvT.nodup hInvT.ok hInvT.sumPnl
          (hInvT.unpaid htF)
      exact ⟨⟨c', d', m', rest, true⟩, txFee,
        .mk (Or.inl ⟨htF, hCmd, f', svmPost, hPerm, hw, rfl, Nat.le_refl _⟩)⟩
  decrease := fun s t u fee hInv _ hEnv hRes => by
    have hInvT := resolvedEnvStar_preserves hInv hEnv
    rcases hRes with ⟨htF, _, f', svmPost, hPerm, hw, huPaid, hFee⟩ | ⟨htT, _, _, rfl, hFee⟩ | ⟨htT, _, rfl, hFee⟩
    · rcases u with ⟨uc, ud, um, urest, upaid⟩
      dsimp only at huPaid hw hPerm
      subst huPaid
      have h' := resolvedStep_preserves_inv hInvT (hInvT.unpaid htF) hPerm hw
      simp only [decide_true, Bool.or_true] at h'
      exact ⟨h', hFee, Or.inl rfl⟩
    · exact ⟨hInvT, hFee, Or.inl htT⟩
    · exact ⟨hInvT, hFee ▸ Nat.zero_le _, Or.inl htT⟩

theorem resolvedValueContract (w : TypedWorld) (mk : Pubkey) (M₀ : Market) (alice : Jb) (txFee : Nat) :
    ValueContract (resolvedGame w mk M₀ alice txFee) aliceCredited
      (fun _ => alice.hdr.capital.toNat + alice.pay M₀) where
  env_lb := fun _ _ _ _ => Nat.le_refl _
  step_lb := fun _ _ _ _ _ _ _ _ => Nat.le_refl _
  goal_val := fun s hInv hGoal => by
    obtain ⟨f', hfa, _, hCap, _, _⟩ := hInv.paid hGoal
    simpa [aliceCredited, hfa] using Nat.le_of_eq hCap.symm

theorem alice_resolved_exit_bounded (w : TypedWorld) (mk : Pubkey) (M₀ : Market) (alice : Jb)
    (txFee : Nat) (s₀ : ResolvedState w mk M₀ alice) (hInv0 : ResolvedInv w mk M₀ alice s₀) :
    ∃ z cost att, PlayAtt (resolvedGame w mk M₀ alice txFee) s₀ 1 att z cost ∧
      att ≤ 1 ∧ z.alicePaid = true ∧ cost ≤ txFee ∧
      alice.hdr.capital.toNat + alice.pay M₀ ≤ aliceCredited z := by
  have hC := resolvedContract w mk M₀ alice txFee
  have hV := resolvedValueContract w mk M₀ alice txFee
  obtain ⟨z, cost, hPlay⟩ := playable (resolvedGame w mk M₀ alice txFee) hC 1 s₀ hInv0
  obtain ⟨att, hAttLe, hPlayAtt⟩ := play_has_attempts hPlay
  have hRank : (resolvedGame w mk M₀ alice txFee).rank s₀ ≤ 1 := by
    cases hs : s₀.alicePaid
    · simp [resolvedGame, hs]
    · simp [resolvedGame, hs]
  obtain ⟨hGoal, hCost, hVal⟩ := valued_play_bound (resolvedGame w mk M₀ alice txFee) hC hV hPlay hInv0 hRank
  exact ⟨z, cost, att, hPlayAtt, hAttLe, hGoal, by simpa [resolvedGame] using hCost, hVal⟩

theorem alice_after_rival_resolved_exit (w : TypedWorld) (mk : Pubkey) (M₀ : Market) (alice : Jb)
    (txFee : Nat) (s₀ t : ResolvedState w mk M₀ alice) (hInv0 : ResolvedInv w mk M₀ alice s₀)
    (hLive : s₀.alicePaid = false) (hEnv : (resolvedGame w mk M₀ alice txFee).env s₀ t) :
    ∃ u fee z rest, GameStep (resolvedGame w mk M₀ alice txFee) t (chooseAlice (observeAlice s₀)) u fee ∧
      Play (resolvedGame w mk M₀ alice txFee) u 0 z rest ∧
      Play (resolvedGame w mk M₀ alice txFee) s₀ 1 z (fee + rest) ∧
      z.alicePaid = true ∧ fee + rest ≤ txFee ∧
      alice.hdr.capital.toNat + alice.pay M₀ ≤ aliceCredited z := by
  have hC := resolvedContract w mk M₀ alice txFee
  have hV := resolvedValueContract w mk M₀ alice txFee
  obtain ⟨u, fee, z, rest, hRes, hTail, hPlay⟩ :=
    anyReply (resolvedGame w mk M₀ alice txFee) hC 0 s₀ t hInv0 (by simp [resolvedGame, hLive]) hEnv
  obtain ⟨hGoal, hCost, hVal⟩ := valued_play_bound (resolvedGame w mk M₀ alice txFee) hC hV hPlay hInv0
    (by simp [resolvedGame, hLive])
  exact ⟨u, fee, z, rest, hRes, hTail, hPlay, hGoal, by simpa [resolvedGame] using hCost, hVal⟩

end Percolator.Verify.AbstractResolvedExitGame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolvedExitGame."
