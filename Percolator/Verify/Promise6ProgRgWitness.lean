/-
  Percolator.Verify.Promise6ProgRgWitness
  Non-vacuity of the compiled rely-guarantee assembly `Promise6ProgRgCompiled` (#176), on `concreteTypedWorld`.
  PROVED here:
  * `witness_inv`: Core's global invariant holds on the concrete two-account database `witnessDb` (a typed DEX
    record with zero buckets and an initialized SPL Token v1 vault owned by the vault PDA).
  * `witness_step` / `witness_trace`: for EVERY schedule `ps : List Prog`, the trace relation is inhabited from
    `witnessDb` by one transaction of each scheduled program, in order. Each step is `executeChainTxnWithCpi` of the
    program's real compiled `dispatch` under `defaultCpiHandler`, on the transaction with no accounts, no signers
    and empty instruction data. All four step constructors and all eight programs are reachable.
  * `witness_interleaved`: the nine-step schedule Core, Insurance, LimitMatcher, Vault, OracleAmm, Incentives,
    Governance, Reward, Core is such a trace, its log names those programs in that order, and it starts in an
    invariant state.
  * `witness_end`: every such run ends in a state that satisfies the invariant and backs the ledger.
  LIMITS of this witness, stated plainly:
  * A transaction with no accounts commits nothing, so EVERY step keeps the account map (`nilTx_accts`). The two
    Core steps carry an empty instruction, which `Core.dispatch` rejects (`dispatch_empty_ix_err`). Whether the
    other seven dispatches reject it is not proved here. The witness shows that the hypotheses of the trace
    relation are jointly satisfiable. It does NOT exhibit a successful or money-moving transaction.
  * `witness_end` follows from the unchanged account map alone. It does not use the headline theorems, which need
    `WaveHandlers concreteTypedWorld`, and this repository has no proof of `WaveHandlers` for any world.
-/
import Percolator.Verify.Promise6ProgRgCompiled
import Percolator.Verify.PromiseToken2022Trace

namespace Percolator.Verify.Promise6ProgRgWitness

open LeanSVM LeanSVM.Verify Percolator.Verify.TypedChainComposition Percolator.Verify.TypedToken2022Guard
open Percolator.Verify.Promise6ProgRgCompiled
open Percolator.Verify.PromiseToken2022Trace (witnessDex)

/-! ### A concrete invariant state -/
/-- An initialized 165-byte SPL Token v1 account owned by the vault PDA: zero mint, zero amount, no delegate, no
    close authority (state byte 108 = 1). -/
def witnessVault : ChainAcct :=
  { Percolator.Verify.PromiseToken2022Trace.witnessVault with owner := splTokenProgId }
/-- The two-account database: the typed DEX record of `PromiseToken2022Trace` and the v1 vault. -/
def witnessDb : AccountDb where
  accts := fun k => if k = concreteTypedWorld.dexKey then some witnessDex
    else if k = concreteTypedWorld.vaultKey then some witnessVault else none
  keysConsistent := fun _ _ h => by
    split at h
    · next hk => exact hk ▸ Option.some.inj h ▸ rfl
    · split at h
      · next hk => exact hk ▸ Option.some.inj h ▸ rfl
      · cases h
/-- **Core's invariant holds on the concrete database.** -/
theorem witness_inv : concreteTypedWorld.Inv witnessDb := by
  have other {k a} (h : witnessDb.accts k = some a) (size : a.data.size ≠ 136) :
      a.owner ≠ concreteTypedWorld.progId := by
    simp only [witnessDb] at h
    split at h
    · exact absurd (Option.some.inj h ▸ by decide +kernel) size
    · split at h
      · exact Option.some.inj h ▸ by decide +kernel
      · cases h
  exact ⟨witnessDex, witnessVault, by simp [witnessDb], ⟨rfl, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, show _ + _ + _ + _ + _ = _ by decide +kernel,
    by simp [witnessDb, concreteTypedWorld_vault_ne_dex],
    ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun k a h m _ => absurd m.1 (other h (m.2.1 ▸ by decide)),
    fun k a h p _ => absurd p.1 (other h (p.2.1 ▸ by decide))⟩

/-! ### One real transaction per program -/
/-- Program ids of the witness deployment: Core's own id, and seven distinct ids for the companions. -/
def witnessPid : Prog → Pubkey
  | .core => concreteTypedWorld.progId
  | .limitMatcher => ⟨1, 0, 0, 0⟩
  | .oracleAmm => ⟨2, 0, 0, 0⟩
  | .insurance => ⟨3, 0, 0, 0⟩
  | .vault => ⟨4, 0, 0, 0⟩
  | .incentives => ⟨5, 0, 0, 0⟩
  | .governance => ⟨6, 0, 0, 0⟩
  | .reward => ⟨7, 0, 0, 0⟩
/-- The transaction of program `p` with no accounts, no signers and empty instruction data, run through the real
    compiled `p.dispatch` under `defaultCpiHandler`. -/
def nilTx (p : Prog) (c : AccountDb) : AccountDb :=
  executeChainTxnWithCpi c (witnessPid p) p.dispatch [] [] ByteArray.empty defaultCpiHandler
/-- A transaction with no accounts keeps the account map, whether it succeeds or reverts. -/
theorem nilTx_accts (p : Prog) (c : AccountDb) : (nilTx p c).accts = c.accts := by
  unfold nilTx executeChainTxnWithCpi
  dsimp only
  cases p.dispatch ACC_MEM_LO (serializeTxWithCpi c [] [] ByteArray.empty (witnessPid p) defaultCpiHandler) with
  | err _ _ => rfl
  | ok _ _ => rfl
theorem nil_bounds (c : AccountDb) : AgaveTxBounds c [] [] ByteArray.empty :=
  ⟨by decide, fun _ hm => absurd hm List.not_mem_nil,
    show ACC_MEM_LO.toNat + 8 + 0 + 8 + 0 + 32 < 2 ^ 64 by decide⟩
/-- **Every program has a step**: the account-free transaction of `p` is a compiled step, through the `core`,
    `limitMatcher`, `oracleAmm` or `companion` constructor according to `p`. -/
theorem witness_step (p : Prog) (c : AccountDb) : CompiledPercolator6Step concreteTypedWorld p c (nilTx p c) := by
  cases p
  case core =>
    exact .core c [] [] ByteArray.empty defaultCpiHandler (nil_bounds c) (defaultCpiHandler_satisfies_cpiPolicyAgave _)
      (defaultCpiHandler_token2022NoOwnerEscalation _) (fun _ hk => absurd hk List.not_mem_nil)
      fun _ _ _ _ _ hi _ => absurd hi (Nat.lt_irrefl 0)
  case limitMatcher =>
    exact .limitMatcher _ c [] [] ByteArray.empty defaultCpiHandler (by decide) (by decide) (by decide) (nil_bounds c)
  case oracleAmm =>
    exact .oracleAmm _ c [] [] ByteArray.empty defaultCpiHandler (by decide) (by decide) (by decide) (nil_bounds c)
  all_goals
    exact .companion _ _ c [] [] ByteArray.empty defaultCpiHandler rfl (coreRely_of_accts_eq (nilTx_accts _ c))

/-! ### Interleaved traces -/
/-- The chain after running the schedule `ps` (most recent program first) from `witnessDb`. -/
def witnessChain : List Prog → AccountDb
  | [] => witnessDb
  | p :: ps => nilTx p (witnessChain ps)
/-- The log of that run, oldest step first. -/
def witnessLog : List Prog → List StepLog
  | [] => []
  | p :: ps => witnessLog ps ++ [⟨p, witnessChain ps, witnessChain (p :: ps)⟩]
/-- **Every schedule is a compiled trace** from the concrete invariant state. -/
theorem witness_trace (ps : List Prog) :
    CompiledPercolator6Trace concreteTypedWorld (witnessLog ps) witnessDb (witnessChain ps) := by
  induction ps with
  | nil => exact .refl _
  | cons p ps ih => exact ih.step (witness_step p _)
theorem witnessLog_progs (ps : List Prog) : (witnessLog ps).map StepLog.prog = ps.reverse := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [witnessLog, List.map_append, ih, List.map_cons, List.map_nil, List.reverse_cons]
theorem witnessChain_accts (ps : List Prog) : (witnessChain ps).accts = witnessDb.accts := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact (nilTx_accts p _).trans ih

/-- The nine-step interleaving, most recent first: Core, Reward, Governance, Incentives, OracleAmm, Vault,
    LimitMatcher, Insurance, Core. -/
def schedule : List Prog :=
  [.core, .reward, .governance, .incentives, .oracleAmm, .vault, .limitMatcher, .insurance, .core]
/-- **Concrete multi-program interleaving**: from an invariant state, the nine-step trace exists, and its log
    names Core, Insurance, LimitMatcher, Vault, OracleAmm, Incentives, Governance, Reward, Core in that order. -/
theorem witness_interleaved :
    concreteTypedWorld.Inv witnessDb ∧
    CompiledPercolator6Trace concreteTypedWorld (witnessLog schedule) witnessDb (witnessChain schedule) ∧
    (witnessLog schedule).map StepLog.prog =
      [.core, .insurance, .limitMatcher, .vault, .oracleAmm, .incentives, .governance, .reward, .core] :=
  ⟨witness_inv, witness_trace schedule, witnessLog_progs schedule⟩
/-- The end state of every schedule satisfies Core's invariant, keeps the frozen authorities and backs the
    ledger. This holds because no step changes the account map, with no handler obligation. -/
theorem witness_end (ps : List Prog) :
    concreteTypedWorld.Inv (witnessChain ps) ∧ concreteTypedWorld.Frozen witnessDb (witnessChain ps) ∧
    concreteTypedWorld.liabilities (witnessChain ps) = concreteTypedWorld.vaultBal (witnessChain ps) ∧
    concreteTypedWorld.vaultBal (witnessChain ps) ≤ concreteTypedWorld.splBal (witnessChain ps) :=
  have f := stepFacts_of_accts_eq (w := concreteTypedWorld) (witnessChain_accts ps) witness_inv
  ⟨f.1, f.2.1, (TypedWorld.inv_ledger f.1).1, (TypedWorld.inv_ledger f.1).2⟩

end Percolator.Verify.Promise6ProgRgWitness
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.Promise6ProgRgWitness."
