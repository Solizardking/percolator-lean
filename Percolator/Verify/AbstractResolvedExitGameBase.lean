import Percolator.Verify.AbstractExitGame
import Percolator.Verify.AbstractResolvedExitStep

/-!
Base state, invariant, step, and concrete `Core.dispatch` outcome types for Op 17 (`ClaimResolved`)
exit games (Issue #193).
-/

namespace Percolator.Verify.AbstractResolvedExitGameBase

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels.Specs
open TypedChainComposition TypedChainSums AbstractWindDownAndLiveness TypedOutageExit
open AbstractWindDownComplete AbstractWindDownPlan AbstractWindDownReachableAux
open AbstractWindDownBookBase AbstractWindDownBookTrace AbstractWindDownClaimInv
open AbstractExitGame AbstractResolvedExitStep

/-- Game state pairing ledger state (`c, d, m, unpaid`) with monotone discharge bookkeeping. -/
structure ResolvedState (w : TypedWorld) (mk : Pubkey) (M₀ : Market) (alice : Jb) where
  c : AccountDb
  d : ChainAcct
  m : ChainAcct
  unpaid : List Jb
  alicePaid : Bool

/-- Owner observation: consistent account read of `alice.key` plus public market keys. -/
structure ResolvedObs where
  dexKey : Pubkey
  mktKey : Pubkey
  pflKey : Pubkey
  hasActiveLeg : Bool
  deriving DecidableEq

inductive ResolvedCmd where
  | claim (dexKey mktKey pflKey : Pubkey) (ix : ByteArray)
  | noop

def hasActiveMarketLeg (mk : Pubkey) (f : ChainAcct) : Bool :=
  (List.range 8).any fun i => (legOf f i).active != 0 && (legOf f i).market == mk

def observeAlice {w : TypedWorld} {mk : Pubkey} {M₀ : Market} {alice : Jb}
    (s : ResolvedState w mk M₀ alice) : ResolvedObs :=
  { dexKey := w.dexKey, mktKey := mk, pflKey := alice.key,
    hasActiveLeg := match s.c.accts alice.key with
      | some f => hasActiveMarketLeg mk f | none => false }

def chooseAlice (o : ResolvedObs) : ResolvedCmd :=
  if o.hasActiveLeg then .claim o.dexKey o.mktKey o.pflKey op17Ix else .noop

def aliceCredited {w : TypedWorld} {mk : Pubkey} {M₀ : Market} {alice : Jb}
    (s : ResolvedState w mk M₀ alice) : Nat :=
  match s.c.accts alice.key with | some f => (pflOf f).capital.toNat | none => 0

theorem alice_false_of_live {b : Bool} (hLive : ¬ (b = true)) : b = false :=
  match b with | false => rfl | true => absurd rfl hLive

/-- Book invariant plus frozen entitlement and monotone discharge record for `alice`. -/
structure ResolvedInv (w : TypedWorld) (mk : Pubkey) (M₀ : Market) (alice : Jb)
    (s : ResolvedState w mk M₀ alice) : Prop where
  neDex : alice.key ≠ w.dexKey
  neMkt : alice.key ≠ mk
  gb : GenesisBookInv w s.c
  cdb : ChainDataBounded s.c
  hd : s.c.accts w.dexKey = some s.d
  hm : MarketAt w.progId w.dexKey s.c mk s.m
  res : (mktOf s.m).status = STATUS_RESOLVED
  nodup : (w.dexKey :: mk :: s.unpaid.map Jb.key).Nodup
  ok : ∀ j ∈ s.unpaid, ClaimantOk w mk s.c j
  sumPnl : (s.unpaid.map (·.leg.posPnl.toNat)).sum = (mktOf s.m).totalPosPnl.toNat
  payEq : ∀ j ∈ s.unpaid, j.pay (mktOf s.m) = j.pay M₀
  unpaid : s.alicePaid = false → alice ∈ s.unpaid
  paid : s.alicePaid = true → ∃ f', s.c.accts alice.key = some f' ∧
    PortfolioAt w.progId w.dexKey s.c alice.key f' ∧
    (pflOf f').capital.toNat = alice.hdr.capital.toNat + alice.pay M₀ ∧
    (∀ i < 8, (legOf f' i).active ≠ 0 → (legOf f' i).market ≠ mk) ∧
    (∀ j ∈ s.unpaid, j.key ≠ alice.key)

private theorem mem_eq_of_key_eq {xs : List Jb} (hnd : (xs.map Jb.key).Nodup)
    {a b : Jb} (ha : a ∈ xs) (hb : b ∈ xs) (hk : a.key = b.key) : a = b := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    have hndc := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact absurd (hk ▸ List.mem_map_of_mem hb') hndc.1
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd (hk.symm ▸ List.mem_map_of_mem ha') hndc.1
      · exact ih hndc.2 ha' hb'

/-- Single admissible rival/crank `ClaimResolved` step on any `j ∈ s.unpaid`. -/
def ResolvedEnvStep (w : TypedWorld) (mk : Pubkey) (M₀ : Market) (alice : Jb)
    (s s' : ResolvedState w mk M₀ alice) : Prop :=
  ∃ j ∈ s.unpaid, ∃ f' t,
    s.unpaid.Perm (j :: s'.unpaid) ∧
    ResolvedStepWitness w mk s.c s.m j s'.unpaid s'.c s'.d s'.m f' t ∧
    s'.alicePaid = (s.alicePaid || decide (j.key = alice.key))

/-- Result of executing Alice's prepared command against post-interference state `t`:
    either real `Core.dispatch` Op 17 success, `Core.dispatch`-verified stale refusal, or `noop`. -/
def ResolvedResult (w : TypedWorld) (mk : Pubkey) (M₀ : Market) (alice : Jb) (txFee : Nat)
    (t : ResolvedState w mk M₀ alice) (a : ResolvedCmd)
    (u : ResolvedState w mk M₀ alice) (fee : Nat) : Prop :=
  (t.alicePaid = false ∧ a = .claim w.dexKey mk alice.key op17Ix ∧ ∃ f' svmPost,
    t.unpaid.Perm (alice :: u.unpaid) ∧
    ResolvedStepWitness w mk t.c t.m alice u.unpaid u.c u.d u.m f' svmPost ∧
    u.alicePaid = true ∧ fee ≤ txFee) ∨
  (t.alicePaid = true ∧ a = .claim w.dexKey mk alice.key op17Ix ∧
    (∀ svmPost, Core.dispatch ACC_MEM_LO
      (serializeTx t.c (op17Metas w.dexKey mk alice.key) [] op17Ix w.progId) ≠ .ok () svmPost) ∧
    u = t ∧ fee ≤ txFee) ∨
  (t.alicePaid = true ∧ a = .noop ∧ u = t ∧ fee = 0)

/-- Concrete runtime outcome relation defined directly in terms of `Core.dispatch` (`.ok`/`.err`),
    without pre-baking `t.alicePaid` flags into the `.claim` constructors. -/
inductive ConcreteDispatchOutcome (w : TypedWorld) (mk : Pubkey) (M₀ : Market) (alice : Jb)
    (txFee : Nat) (t : ResolvedState w mk M₀ alice) :
    ResolvedCmd → ResolvedState w mk M₀ alice → Nat → Prop where
  | dispatchOk {f' svmPost rest u fee} :
      Core.dispatch ACC_MEM_LO
        (serializeTx t.c (op17Metas w.dexKey mk alice.key) [] op17Ix w.progId) = .ok () svmPost →
      t.unpaid.Perm (alice :: rest) →
      ResolvedStepWitness w mk t.c t.m alice rest u.c u.d u.m f' svmPost →
      u.unpaid = rest → u.alicePaid = true → fee ≤ txFee →
      ConcreteDispatchOutcome w mk M₀ alice txFee t (.claim w.dexKey mk alice.key op17Ix) u fee
  | dispatchErr {err svmPost fee} :
      Core.dispatch ACC_MEM_LO
        (serializeTx t.c (op17Metas w.dexKey mk alice.key) [] op17Ix w.progId) = .err err svmPost →
      fee ≤ txFee →
      ConcreteDispatchOutcome w mk M₀ alice txFee t (.claim w.dexKey mk alice.key op17Ix) t fee
  | noop :
      t.alicePaid = true →
      ConcreteDispatchOutcome w mk M₀ alice txFee t .noop t 0

def resolvedGame (w : TypedWorld) (mk : Pubkey) (M₀ : Market) (alice : Jb) (txFee : Nat) :
    Game (ResolvedState w mk M₀ alice) ResolvedObs ResolvedCmd where
  inv := ResolvedInv w mk M₀ alice
  goal := fun s => s.alicePaid = true
  observe := observeAlice
  choose := chooseAlice
  rank := fun s => if s.alicePaid then 0 else 1
  env := EnvStar (ResolvedEnvStep w mk M₀ alice)
  ready := fun s a => s.alicePaid = false ∧ a = .claim w.dexKey mk alice.key op17Ix
  result := ResolvedResult w mk M₀ alice txFee
  cap := txFee

theorem activeLeg_obs_of_mem {w : TypedWorld} {mk : Pubkey} {M₀ : Market} {alice : Jb}
    {s : ResolvedState w mk M₀ alice} (hInv : ResolvedInv w mk M₀ alice s)
    (hMem : alice ∈ s.unpaid) : (observeAlice s).hasActiveLeg = true := by
  have ha := hInv.ok alice hMem
  dsimp only [observeAlice, hasActiveMarketLeg]
  rw [ha.1.1, List.any_eq_true]
  exact ⟨alice.idx.toNat, List.mem_range.mpr ha.2.1, by simp [bne_iff_ne, ha.2.2.1, ha.2.2.2.1]⟩

theorem resolvedStep_preserves_inv {w : TypedWorld} {mk : Pubkey} {M₀ : Market} {alice : Jb}
    {s : ResolvedState w mk M₀ alice} (hInv : ResolvedInv w mk M₀ alice s)
    {j : Jb} (hj : j ∈ s.unpaid) {rest : List Jb} {c' : AccountDb} {d' m' f' : ChainAcct}
    {t : SvmState} (hPerm : s.unpaid.Perm (j :: rest))
    (hw : ResolvedStepWitness w mk s.c s.m j rest c' d' m' f' t) :
    ResolvedInv w mk M₀ alice ⟨c', d', m', rest, s.alicePaid || decide (j.key = alice.key)⟩ := by
  obtain ⟨hNeD, hNeM, gb, hcdb, hd, hm, hRes, hnd, hcs, hSum, hPayM0, hUnpaid, hPaid⟩ := hInv
  have hPayM0' : ∀ j' ∈ rest, j'.pay (mktOf m') = j'.pay M₀ := fun j' hj' =>
    (hw.payEq j' hj').trans (hPayM0 j' (hPerm.mem_iff.mpr (List.mem_cons_of_mem _ hj')))
  have hndS : (s.unpaid.map Jb.key).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
  have hndJR : ((j :: rest).map Jb.key).Nodup := (hPerm.map Jb.key).nodup_iff.mp hndS
  refine ⟨hNeD, hNeM, hw.gb, hw.cdb, hw.hd, hw.hm, hw.res, hw.nodup, hw.restOk, hw.sumPnl, hPayM0', ?_, ?_⟩
  · intro hF
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hF
    rcases List.mem_cons.mp (hPerm.mem_iff.mp (hUnpaid hF.1)) with rfl | hR
    · exact absurd rfl hF.2
    · exact hR
  · intro hT
    by_cases hPrev : s.alicePaid = true
    · obtain ⟨fa, hfa, hpf, hcap, hno, hnot⟩ := hPaid hPrev
      have hFr := hw.frame alice.key hNeD hNeM (hnot j hj).symm
      exact ⟨fa, hFr.trans hfa, ⟨hFr.trans hpf.1, hpf.2⟩, hcap, hno, fun j' hj' =>
        hnot j' (hPerm.mem_iff.mpr (List.mem_cons_of_mem _ hj'))⟩
    · have hNF := alice_false_of_live hPrev
      have hEqKey : j.key = alice.key := by
        simp [hNF] at hT
        exact hT
      have hEqJob : j = alice := mem_eq_of_key_eq hndS hj (hUnpaid hNF) hEqKey
      subst hEqJob
      have hCapEq : (pflOf f').capital.toNat = j.hdr.capital.toNat + j.pay M₀ := by
        rw [hw.capNat, hPayM0 j hj]
      exact ⟨f', hw.hf, hw.pfAt, hCapEq, hw.noLeg, fun j' hj' hEq =>
        (List.nodup_cons.mp hndJR).1 (hEq ▸ List.mem_map_of_mem hj')⟩

theorem resolvedEnvStep_preserves_inv {w : TypedWorld} {mk : Pubkey} {M₀ : Market} {alice : Jb}
    {s s' : ResolvedState w mk M₀ alice} (hInv : ResolvedInv w mk M₀ alice s)
    (hStep : ResolvedEnvStep w mk M₀ alice s s') : ResolvedInv w mk M₀ alice s' := by
  obtain ⟨j, hj, f', t, hPerm, hw, hPaid⟩ := hStep
  rcases s' with ⟨c', d', m', rest', paid'⟩
  dsimp only at hPaid hw hPerm
  subst hPaid
  exact resolvedStep_preserves_inv hInv hj hPerm hw

theorem resolvedEnvStar_preserves {w : TypedWorld} {mk : Pubkey} {M₀ : Market} {alice : Jb}
    {s t : ResolvedState w mk M₀ alice} (hInv : ResolvedInv w mk M₀ alice s)
    (hEnv : EnvStar (ResolvedEnvStep w mk M₀ alice) s t) : ResolvedInv w mk M₀ alice t :=
  envStar_preserves (fun a b hI (hSt : ResolvedEnvStep w mk M₀ alice a b) =>
    resolvedEnvStep_preserves_inv hI hSt) hInv hEnv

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

/-- Direct raw-dispatch embedding: ANY successful `Core.dispatch` Op 17 run from a `ResolvedInv`
    state embeds into `ResolvedResult` with post-chain committed from `post` (deriving
    `t.alicePaid = false`, `ResolvedStepWitness`, and `t.unpaid.Perm` rather than assuming them). -/
theorem raw_dispatch_ok_implies_resolvedResult {w : TypedWorld} {mk : Pubkey} {M₀ : Market}
    {alice : Jb} {txFee fee : Nat} {t : ResolvedState w mk M₀ alice} {post : SvmState}
    (hi : ResolvedInv w mk M₀ alice t) (hf : fee ≤ txFee)
    (ho : Core.dispatch ACC_MEM_LO
      (serializeTx t.c (op17Metas w.dexKey mk alice.key) [] op17Ix w.progId) = .ok () post) :
    ∃ u, u.c = commitTx t.c (op17Metas w.dexKey mk alice.key) [] post ∧
      ResolvedResult w mk M₀ alice txFee t (.claim w.dexKey mk alice.key op17Ix) u fee := by
  have htF : t.alicePaid = false := by
    cases hP : t.alicePaid
    · rfl
    · exact absurd ho (stale_rejects_of_paid hi hP post)
  obtain ⟨rest, c', d', m', f', svmPost, hPerm, hw⟩ :=
    resolved_claim_step_of_mem hi.gb hi.cdb hi.hd hi.hm hi.res hi.nodup hi.ok hi.sumPnl (hi.unpaid htF)
  have hDisp := hw.dispatch
  rw [hDisp] at ho
  cases ho
  exact ⟨⟨c', d', m', rest, true⟩, hw.commit, Or.inl ⟨htF, rfl, f', post, hPerm, hw, rfl, hf⟩⟩

end Percolator.Verify.AbstractResolvedExitGameBase

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolvedExitGameBase."
