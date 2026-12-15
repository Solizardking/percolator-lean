import Percolator.Verify.AbstractCpiWitnessFrame
import LeanSVM.Verify.ConstructiveAuto
import LeanSVM.Verify.Hygiene
/-! # Shared Symbolic CPI-Witness Runner (`AbstractCpiWitnessKit`, Issue #171)

Leaf 3 adds the SPL `TransferChecked` step under `defaultCpiHandler` for callees that are stepped
symbolically (balance debit and credit, every other valid word untouched, direct-diff baseline tracked), and
`linked_cpi_commit`, the end-to-end composition of a caller prefix, a `CpiStepBundle` and a `commitCheck`. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractCpiWitnessKit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec LeanSVM.Verify.TxForward AccountView

/-! ### Decidable account equality and checked step results -/

def acctEqb (a b : ChainAcct) : Bool :=
  a.key == b.key && a.owner == b.owner && a.lamports == b.lamports &&
    a.data.data == b.data.data && a.executable == b.executable

theorem acctEqb_eq {a b : ChainAcct} (h : acctEqb a b = true) : a = b := by
  rcases a with ⟨k1, o1, l1, ⟨d1⟩, e1⟩
  rcases b with ⟨k2, o2, l2, ⟨d2⟩, e2⟩
  simp only [acctEqb, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl

def optAcctEqb : Option ChainAcct → Option ChainAcct → Bool
  | none, none => true
  | some a, some b => acctEqb a b
  | _, _ => false

theorem optAcctEqb_eq {a b : Option ChainAcct} (h : optAcctEqb a b = true) : a = b := by
  match a, b with
  | none, none => rfl
  | some _, some _ => exact congrArg some (acctEqb_eq h)
  | none, some _ | some _, none => exact Bool.noConfusion h

def checkedResult (result : SvmStep Unit) (post : SvmState → Prop) [∀ t, Decidable (post t)] : Bool :=
  match result with
  | .ok _ t => decide (post t)
  | .err _ _ => false

theorem checkedResult_ok {result : SvmStep Unit} {post : SvmState → Prop} [∀ t, Decidable (post t)]
    (h : checkedResult result post = true) : ∃ sPost, result = .ok () sPost ∧ post sPost := by
  unfold checkedResult at h
  cases hR : result with
  | err _ _ => simp [hR] at h
  | ok u t =>
    cases u
    simp only [hR, decide_eq_true_eq] at h
    exact ⟨t, rfl, h⟩

/-- Post-state of a step as a closed term, so that separate kernel checks talk about the same state. -/
def stepPost {α : Type} (step : SvmStep α) : SvmState :=
  match step with
  | .ok _ s => s
  | .err _ s => s

/-- Decidable check that a step succeeded with result `r`. -/
def stepOkVal {α : Type} [DecidableEq α] (step : SvmStep α) (r : α) : Bool :=
  match step with
  | .ok x _ => decide (x = r)
  | .err _ _ => false

theorem of_stepOkVal {α : Type} [DecidableEq α] {step : SvmStep α} {r : α} (h : stepOkVal step r = true) :
    step = .ok r (stepPost step) := by
  unfold stepOkVal at h
  cases step with
  | err _ _ => cases h
  | ok x s => exact of_decide_eq_true h ▸ rfl

/-! ### Commit readback -/

theorem commitTx_congr_mem (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) {s t : SvmState}
    (h : s.mem = t.mem) : commitTx c metas sg s = commitTx c metas sg t := by
  have hBare (x : SvmState) : readChainAcctFromSlot x = readChainAcctFromSlot { mem := x.mem } := rfl
  have hRd : readChainAcctFromSlot s = readChainAcctFromSlot t := by rw [hBare s, hBare t, h]
  have hGo (all : List TxAccMeta) (sp : List SerializedAccSpec) (ms : List TxAccMeta) :
      ∀ (ss : List SerializedAccSpec) (idx : Nat) (acc : Pubkey → Option ChainAcct),
        commitAcctsGo all sp s idx ms ss acc = commitAcctsGo all sp t idx ms ss acc := by
    induction ms with
    | nil => exact fun _ _ _ => rfl
    | cons m ms ih =>
      intro ss idx acc
      cases ss with
      | nil => rfl
      | cons spec ss => simp only [commitAcctsGo, hRd, ih]
  exact chain_eq_of_accts_eq rfl rfl rfl rfl rfl rfl fun k => congrFun (hGo metas _ metas _ 0 c.accts) k

/-- Committed accounts read back from a bare memory image agree with `target` on every `dirty` key. -/
def commitCheck (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (mem : Ptr → UInt8) (target : Chain)
    (dirty : List Pubkey) : Bool :=
  metas.all (fun m => !m.isWritable || dirty.contains m.key) &&
  dirty.all fun k => optAcctEqb ((commitTx c metas sg { mem := mem }).accts k) (target.accts k)

/-- **Commit readback**: `commitCheck` on the post-memory plus read-only agreement gives the target chain. -/
theorem commitTx_eq_of_commitCheck {c target : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {s : SvmState}
    {dirty : List Pubkey} (hChk : commitCheck c metas sg s.mem target dirty = true)
    (hClean : ∀ k, metaIsWritable metas k = false → c.accts k = target.accts k)
    (hSl : c.slot = target.slot := by rfl)
    (hEst : c.epochStartTimestamp = target.epochStartTimestamp := by rfl) (hEp : c.epoch = target.epoch := by rfl)
    (hLse : c.leaderScheduleEpoch = target.leaderScheduleEpoch := by rfl)
    (hUt : c.unixTimestamp = target.unixTimestamp := by rfl) (hRent : c.rent = target.rent := by rfl) :
    commitTx c metas sg s = target := by
  rw [commitCheck, Bool.and_eq_true] at hChk
  refine chain_eq_of_accts_eq hSl hEst hEp hLse hUt hRent fun k => ?_
  cases hw : metaIsWritable metas k with
  | false => exact (commitTx_readOnly_eq c metas sg s hw).trans (hClean k hw)
  | true =>
    obtain ⟨m, hm, hmk⟩ := List.any_eq_true.mp hw
    simp only [Bool.and_eq_true, beq_iff_eq] at hmk
    have hD := List.all_eq_true.mp hChk.1 m hm
    simp only [hmk.2, Bool.not_true, Bool.false_or] at hD
    exact (congrArg (·.accts k) (commitTx_congr_mem c metas sg (s := s) (t := { mem := s.mem }) rfl)).trans
      (optAcctEqb_eq (List.all_eq_true.mp hChk.2 k (hmk.1 ▸ List.mem_of_elem_eq_true hD)))

/-! ### SPL `TransferChecked` under `defaultCpiHandler` -/

/-- `sysInvokeSignedC` refreshes an installed direct-diff baseline and never touches the slot table. -/
theorem invoke_baseline {s t : SvmState} {ix infos n seeds ns rc : UInt64}
    (run : sysInvokeSignedC ix infos n seeds ns s = .ok rc t) :
    t.cpiBaselineMem = (if s.cpiBaselineMem.isSome then some t.mem else s.cpiBaselineMem) ∧
      t.cpiBaselineSlots = s.cpiBaselineSlots := by
  unfold sysInvokeSignedC at run
  dsimp only at run
  repeat first | split at run | contradiction
  all_goals cases run
  all_goals simp_all

/-- The whole `CPI.tokenTransferChecked` wrapper tracks the direct-diff baseline like its one syscall. -/
theorem tokenTransferChecked_baseline {s t : SvmState} {token src mint dst auth : AccountView} {amount : UInt64}
    {dec : UInt8} (room : StackRoom s 377)
    (run : CPI.tokenTransferChecked token src mint dst auth amount dec s = .ok () t) :
    t.cpiBaselineMem = (if s.cpiBaselineMem.isSome then some t.mem else s.cpiBaselineMem) ∧
      t.cpiBaselineSlots = s.cpiBaselineSlots := by
  have hDef : CPI.tokenTransferChecked token src mint dst auth amount dec s = (do
      let accs4 ← stackAlloc 32
      storeU64 accs4 0 src
      storeU64 accs4 8 mint
      storeU64 accs4 16 dst
      storeU64 accs4 24 auth
      SplTokenSpecs.mirrorExecTransferChecked token accs4 amount dec 0) s := rfl
  rw [hDef] at run
  unfold SplTokenSpecs.mirrorExecTransferChecked at run
  svm_symexec +split run
  · obtain ⟨⟨⟩, s₁₈, hwI, hRest⟩ := (bind_ok_iff ..).mp run
    obtain ⟨rc, s₁₉, hcpi, hReq⟩ := (bind_ok_iff ..).mp hRest
    obtain ⟨hBase, hSlots⟩ := invoke_baseline hcpi
    have hT : t = s₁₉ := by
      unfold SolanaM.require at hReq
      split at hReq
      · exact (SvmStep.ok.inj hReq).2.symm
      · cases hReq
    have e18 : s₁₈.cpiBaselineMem = s₁₇.cpiBaselineMem ∧ s₁₈.cpiBaselineSlots = s₁₇.cpiBaselineSlots := by
      generalize buf + 40 = mp, buf + 328 = dp, token.keyPtr = pk at hwI
      cases hwI
      exact ⟨rfl, rfl⟩
    have mf {p a : Ptr} {w sg : UInt8} {x y : SvmState} (h : CPI.writeMeta p a w sg x = .ok () y) :
        y.cpiBaselineMem = x.cpiBaselineMem ∧ y.cpiBaselineSlots = x.cpiBaselineSlots := by
      cases h
      exact ⟨rfl, rfl⟩
    have inf {p a : Ptr} {x y : SvmState} (h : CPI.writeAccountInfo p a x = .ok () y) :
        y.cpiBaselineMem = x.cpiBaselineMem ∧ y.cpiBaselineSlots = x.cpiBaselineSlots := by
      cases h
      exact ⟨rfl, rfl⟩
    have base : s₁₈.cpiBaselineMem = s.cpiBaselineMem := by
      rw [e18.1, (inf hwriteAccountInfo_3).1, (inf hwriteAccountInfo_2).1, (inf hwriteAccountInfo_1).1,
        (inf hwriteAccountInfo).1, (mf hwriteMeta_3).1, (mf hwriteMeta_2).1, (mf hwriteMeta_1).1, (mf hwriteMeta).1]
      simp only [hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
      rfl
    have slots : s₁₈.cpiBaselineSlots = s.cpiBaselineSlots := by
      rw [e18.2, (inf hwriteAccountInfo_3).2, (inf hwriteAccountInfo_2).2, (inf hwriteAccountInfo_1).2,
        (inf hwriteAccountInfo).2, (mf hwriteMeta_3).2, (mf hwriteMeta_2).2, (mf hwriteMeta_1).2, (mf hwriteMeta).2]
      simp only [hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
      rfl
    subst hT
    exact ⟨base ▸ hBase, hSlots.trans slots⟩

/-- **SPL `TransferChecked` step**: source debited, destination credited, every valid 8-byte word off the two
    balance words untouched, and the callee direct-diff baseline tracked. -/
theorem spl_transferChecked_step {s : SvmState} {token src mint dst auth : AccountView} {amount : UInt64}
    {dec : UInt8} (input : TransferInputs s token src mint dst auth amount dec) (room : StackRoom s 377)
    (signer : SplTokenSpecs.accCallerSigner s auth = true) :
    ∃ t, CPI.tokenTransferChecked token src mint dst auth amount dec s = .ok () t ∧
      splBalance t src = splBalance s src - amount ∧ splBalance t dst = splBalance s dst + amount ∧
      MemStackOr s t (transferBalanceWrites src dst) ∧
      (∀ p, SpanValid p 8 → spansDisjoint (src.dataPtr + 64) 8 p 8 → spansDisjoint (dst.dataPtr + 64) 8 p 8 →
        t.readU64 p = s.readU64 p) ∧
      t.cpiBaselineMem = (if s.cpiBaselineMem.isSome then some t.mem else s.cpiBaselineMem) ∧
      t.cpiBaselineSlots = s.cpiBaselineSlots := by
  obtain ⟨⟨⟩, t, exec, hSrc, hDst⟩ := tokenTransferChecked_succeeds input room signer
  exact ⟨t, exec.run, hSrc, hDst, exec.mem, fun p hv h1 h2 => exec.mem.readU64_disjoint hv fun _ hx h =>
    h.elim (not_inSpan_of_spansDisjoint h1 hx) (not_inSpan_of_spansDisjoint h2 hx),
    tokenTransferChecked_baseline room exec.run⟩

/-! ### End-to-end composition -/

/-- **Linked CPI witness**: any program `prog` that reaches a linked `sysInvokeSignedC` from `sPre` and keeps
    the syscall's memory to its end commits to `target` once the step bundle and the commit check hold. -/
theorem linked_cpi_commit {calleeId : Pubkey} {calleeProg : SvmProgram} {fallback : VerifyCpiHandler}
    {prog : SolanaM Unit} {s0 sPre u : SvmState} {ix infos n sp sn : UInt64} {specs : List SerializedAccSpec}
    {dpairs : List (List BufPiece × Nat × SerializedAccSpec)} {ixData : ByteArray} {c target : Chain}
    {metas : List TxAccMeta} {sg dirty : List Pubkey}
    (b : CpiStepBundle calleeId calleeProg fallback sPre u ix infos n sp sn specs dpairs ixData)
    (hProg : ∀ sCpi, sysInvokeSignedC ix infos n sp sn sPre = .ok 0 sCpi →
      ∃ s2, prog s0 = .ok () s2 ∧ s2.mem = sCpi.mem)
    (hChk : commitCheck c metas sg (cpiPostMem sPre u (cpiInv sPre ix infos n sp sn) specs) target dirty = true)
    (hClean : ∀ k, metaIsWritable metas k = false → c.accts k = target.accts k)
    (hSl : c.slot = target.slot := by rfl)
    (hEst : c.epochStartTimestamp = target.epochStartTimestamp := by rfl) (hEp : c.epoch = target.epoch := by rfl)
    (hLse : c.leaderScheduleEpoch = target.leaderScheduleEpoch := by rfl)
    (hUt : c.unixTimestamp = target.unixTimestamp := by rfl) (hRent : c.rent = target.rent := by rfl) :
    ∃ s2, prog s0 = .ok () s2 ∧ commitTx c metas sg s2 = target := by
  obtain ⟨sCpi, hSys, hMem, -⟩ := b.invoke
  obtain ⟨s2, hRun, hEq⟩ := hProg sCpi hSys
  exact ⟨s2, hRun, commitTx_eq_of_commitCheck ((hEq.trans hMem) ▸ hChk) hClean hSl hEst hEp hLse hUt hRent⟩

open Lean Elab Tactic Meta in
/-- Close `a = b` with `Eq.refl a`, leaving the definitional check to the kernel.  Used for function-valued
    state fields of a closed `stepPost` state (the linked `cpiHandler`), which have no `Decidable` equality. -/
elab "cpi_kernel_rfl" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (ty, lhs, _) := t.eq? | throwError "cpi_kernel_rfl: goal is not an equality"
  g.assign (mkApp2 (mkConst ``Eq.refl [← getLevel ty]) ty lhs)

end Percolator.Verify.AbstractCpiWitnessKit
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCpiWitnessKit."
