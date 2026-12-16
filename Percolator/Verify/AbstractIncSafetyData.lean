import Percolator.Verify.TypedIncWitnessFixture
import Percolator.Verify.AbstractIncClaimLayout

/-!
# Concrete Multi-Step Witness Data, Chains, and `commitTx` Verification Helpers

Defines the canonical `InitEpochPool` and `SubmitReceipt` metadata/instruction payloads,
concrete post-step account states (`pool1Acct`, `pool3Acct`, `chk3Acct`), intermediate chains
`witnessChain1..4`, and generic `decide +kernel` helpers for `commitTx` readback.
-/

namespace Percolator.Verify.AbstractIncSafetyData

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxBuilderAuto
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedGovWitnessFixture
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.TypedIncDispatchStep
open Percolator.Verify.TypedIncWitnessFixture

/-- Canonical 3-account meta list for `InitEpochPool` (op 1). -/
def initPoolMetas (cfgKey targetKey poolKey : Pubkey) : List TxAccMeta :=
  mkMetas [(cfgKey, false), (targetKey, false), (poolKey, true)]

/-- Canonical 9-byte instruction data `[1, epoch : u64]` for `InitEpochPool`. -/
def initPoolIx (epoch : UInt64) : ByteArray := mkIxU8U64 1 epoch

/-- Canonical 6-account meta list for `SubmitReceipt` (op 2). -/
def submitMetas (cfgKey targetKey poolKey chkKey rcptKey ownerKey : Pubkey) : List TxAccMeta :=
  mkMetas [(cfgKey, false), (targetKey, false), (poolKey, true),
    (chkKey, true), (rcptKey, false), (ownerKey, false)]

/-- Canonical 2-byte instruction data `[2, forfeitPrev]` for `SubmitReceipt`. -/
def submitIx (forfeitPrev : UInt8) : ByteArray := ByteArray.mk #[2, forfeitPrev]

/-- Concrete `EpochPool` payload after `InitEpochPool (cap = 500)` / `SubmitReceipt`. -/
def poolData (totalScore : UInt64) : ByteArray :=
  wU32 INC_POOL_MAGIC ++ wZeros 4 ++ wPubkey witnessIncCfgKey ++
    wU64 0 ++ wU64 500 ++ wU64 totalScore ++ wU64 0 ++ wPubkey witnessIncTarget

/-- Concrete `ReceiptCheckpoint` payload after `SubmitReceipt (slot = 200, score = 1000)`. -/
def chk3Data : ByteArray :=
  wU32 INC_CHK_MAGIC ++ wZeros 4 ++ wPubkey witnessIncCfgKey ++ wPubkey witnessIncTarget ++
    wPubkey witnessIncReceipt ++ wPubkey witnessIncOwner ++ wU64 0 ++ wU64 200 ++ wU64 1000

def pool1Acct : ChainAcct := ⟨witnessIncPool0, witnessIncProg, 1000000, poolData 0, false⟩
def pool3Acct : ChainAcct := ⟨witnessIncPool0, witnessIncProg, 1000000, poolData 1000, false⟩
def chk3Acct : ChainAcct := ⟨witnessIncChk, witnessIncProg, 1000000, chk3Data, false⟩

/-- Update `c.slot` and override accounts matching `upds` by key. -/
def chainUpd (c : Chain) (slot : UInt64) (upds : List ChainAcct) : Chain where
  accts := fun k => match upds.find? (fun a => a.key == k) with
    | some a => some a
    | none => c.accts k
  slot := slot
  epochStartTimestamp := c.epochStartTimestamp
  epoch := c.epoch
  leaderScheduleEpoch := c.leaderScheduleEpoch
  unixTimestamp := c.unixTimestamp
  rent := c.rent
  keysConsistent := by
    intro k x hx
    cases hF : upds.find? (fun a => a.key == k) with
    | some a =>
      simp only [hF] at hx
      cases hx
      have hBeq : (x.key == k) = true := List.find?_some (p := fun a : ChainAcct => a.key == k) hF
      exact beq_iff_eq.mp hBeq
    | none =>
      simp only [hF] at hx
      exact c.keysConsistent k x hx

def witnessChain1 : Chain := chainUpd witnessIncChain0 100 [pool1Acct]
def witnessChain2 : Chain := { witnessChain1 with slot := 200 }
def witnessChain3 : Chain := chainUpd witnessChain2 200 [pool3Acct, chk3Acct]
def witnessChain4 : Chain := { witnessChain3 with slot := 260 }

/-- Structural boolean equality on `ChainAcct` for kernel-decidable post-state checks. -/
def acctEq (a b : ChainAcct) : Bool :=
  decide (a.key = b.key ∧ a.owner = b.owner ∧ a.lamports = b.lamports ∧
    a.data.data = b.data.data ∧ a.executable = b.executable)

theorem acctEq_eq {a b : ChainAcct} (h : acctEq a b = true) : a = b := by
  cases a with
  | mk k1 o1 l1 d1 e1 =>
    cases b with
    | mk k2 o2 l2 d2 e2 =>
      cases d1
      cases d2
      simp only [acctEq, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      rfl

def optAcctEq (o : Option ChainAcct) (b : ChainAcct) : Bool :=
  match o with
  | some a => acctEq a b
  | none => false

theorem optAcctEq_eq {o : Option ChainAcct} {b : ChainAcct} (h : optAcctEq o b = true) :
    o = some b := by
  cases o with
  | none => cases h
  | some a => exact congrArg some (acctEq_eq h)

/-- Executable checker verifying that `IncentivesModule.dispatch` succeeds and commits `exps`. -/
def checkIncDispatch (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (exps : List ChainAcct) : Bool :=
  match IncentivesModule.dispatch ACC_MEM_LO (serializeTx c metas sg ix witnessIncProg) with
  | .ok () sPost =>
    let c' := commitTx c metas sg sPost
    exps.all (fun a => optAcctEq (c'.accts a.key) a)
  | .err _ _ => false

/-- Soundness of `checkIncDispatch` with writable-key exclusivity, producing `CompiledIncStep`. -/
theorem compiled_incDispatch_of_check {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {exps : List ChainAcct}
    (hB : AgaveTxBounds c metas sg ix)
    (hNS : witnessIncCfg.incAuthKey ∉ sg)
    (hCfg : metas[0]?.map TxAccMeta.key = some witnessIncCfg.cfgKey)
    (hRO : ∀ k, exps.find? (fun a => a.key == k) = none → metaIsWritable metas k = false)
    (hChk : checkIncDispatch c metas sg ix exps = true) :
    ∃ sPost,
      IncentivesModule.dispatch ACC_MEM_LO
        (serializeTx c metas sg ix witnessIncCfg.incProg) = .ok () sPost ∧
      commitTx c metas sg sPost = chainUpd c c.slot exps ∧
      CompiledIncStep witnessIncCfg c (chainUpd c c.slot exps) := by
  cases hD : IncentivesModule.dispatch ACC_MEM_LO (serializeTx c metas sg ix witnessIncProg) with
  | err _ _ => simp [checkIncDispatch, hD] at hChk
  | ok u sPost =>
    cases u
    simp only [checkIncDispatch, hD, List.all_eq_true] at hChk
    have hCommit : commitTx c metas sg sPost = chainUpd c c.slot exps := by
      have hAccts : (commitTx c metas sg sPost).accts = (chainUpd c c.slot exps).accts := by
        funext k
        cases hF : exps.find? (fun a : ChainAcct => a.key == k) with
        | some a =>
          have hBeq : (a.key == k) = true := List.find?_some (p := fun b : ChainAcct => b.key == k) hF
          have hKey : a.key = k := beq_iff_eq.mp hBeq
          have hMem : a ∈ exps := List.mem_of_find?_eq_some hF
          have hEq := optAcctEq_eq (hChk a hMem)
          rw [hKey] at hEq
          simp only [chainUpd, hF]
          exact hEq
        | none =>
          simp only [chainUpd, hF]
          exact commitTx_not_writable_eq c metas sg sPost (hRO k hF)
      cases c with
      | mk accts sl est ep lse ut rt kc =>
        simp only [commitTx, chainUpd, Chain.mk.injEq] at hAccts ⊢
        simpa using hAccts
    have hStep : CompiledIncStep witnessIncCfg c (chainUpd c c.slot exps) :=
      hCommit ▸ CompiledIncStep.incDispatch hB hNS (fun _ hNe => absurd hCfg hNe) hD
    exact ⟨sPost, hD, hCommit, hStep⟩

end Percolator.Verify.AbstractIncSafetyData

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncSafetyData."
