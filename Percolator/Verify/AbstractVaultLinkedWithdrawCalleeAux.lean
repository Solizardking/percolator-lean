import Percolator.Verify.AbstractLinkedCoreClock
import Percolator.Verify.AbstractAuthenticLinkedCpiSpecs
import LeanSVM.Verify.Hygiene

/-!
`ClockReplaySafe` automation and step lemmas for clock-reading Core handlers (Issue #176).

`cr_step`, `cr_acc`, `cr_go` and `cr_delta` derive `ClockReplaySafe` of a compiled `SolanaM` program from
its structure: binds, branches, the load / store / stack / CPI / clock primitives, generated field
accessors, and step lemmas in the local context. The lemmas cover the account checks, cursor walks,
`parseStrict7Trail`, checked arithmetic, `mulDiv64` (through its private 128-bit kernel), the margin formula
and the PDA-signed SPL transfer. They are used by `AbstractVaultLinkedWithdrawCallee` for Core Op 7.
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdrawCalleeAux


open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.VaultOps Percolator.Core.Kernels
open Percolator.Verify.AbstractAuthenticCoreReplayPrims Percolator.Verify.AbstractLinkedCoreClock

/-- One structural step of a `ClockReplaySafe` derivation. -/
macro "cr_step" : tactic => `(tactic| with_reducible first
  | exact cr_pure _ | exact cr_require _ _ | exact cr_rawLoadU8 _ | exact cr_loadU8 _ _
  | exact cr_rawLoadU32 _ | exact cr_loadU32 _ _ | exact cr_rawLoadU64 _ | exact cr_loadU64 _ _
  | exact cr_storeU8 .. | exact cr_storeU32 .. | exact cr_storeU64 .. | exact cr_stackAlloc _
  | exact cr_sysInvokeSignedC .. | exact cr_getClockSlot | exact cr_pubkeyEq _ _
  | exact cr_writeMeta .. | exact cr_writeInfo .. | assumption
  | refine cr_bind ?_ (fun _ => ?_) | refine cr_ite _ ?_ ?_)

open Lean Elab Tactic Meta in
/-- Unfold the head definition of the program in a `ClockReplaySafe` goal (reaches private kernels). -/
elab "cr_delta" : tactic => do
  let g ← getMainGoal
  let t ← g.getType'
  let some m' ← unfoldDefinition? t.appArg! | throwError "cr_delta: cannot unfold"
  let g' ← g.replaceTargetDefEq (mkApp t.appFn! m')
  replaceMainGoal [g']

/-- Close generated field accessors (thin wrappers of the load and store primitives). -/
macro "cr_acc" : tactic => `(tactic| (cr_delta
                                      with_reducible first
                                        | exact cr_loadU8 _ _ | exact cr_loadU32 _ _ | exact cr_loadU64 _ _
                                        | exact cr_storeU8 .. | exact cr_storeU32 .. | exact cr_storeU64 ..))

macro "cr_go" : tactic => `(tactic| (repeat' cr_step
                                     all_goals try cr_acc))

theorem cr_reqNonDup (a : AccountView) (e : UInt64) : ClockReplaySafe (AccountView.requireNonDup a e) := by
  unfold AccountView.requireNonDup
  cr_go

theorem cr_reqSigner (a : AccountView) : ClockReplaySafe (AccountView.requireSigner a) := by
  unfold AccountView.requireSigner AccountView.isSigner
  cr_go

theorem cr_reqWritable (a : AccountView) : ClockReplaySafe (AccountView.requireWritable a) := by
  unfold AccountView.requireWritable AccountView.isWritable
  cr_go

theorem cr_reqKeyEq (p1 p2 : Ptr) (e : UInt64) : ClockReplaySafe (requireKeyEq p1 p2 e) := by
  unfold requireKeyEq
  cr_go

theorem cr_reqKeyNe (p1 p2 : Ptr) (e : UInt64) : ClockReplaySafe (requireKeyNe p1 p2 e) := by
  unfold requireKeyNe
  cr_go

theorem cr_nextCursor (a : AccountView) : ClockReplaySafe (AccountView.nextCursor a) := by
  unfold AccountView.nextCursor
  cr_go

theorem cr_skipAccs : ∀ k (cur : AccountView) (n : UInt64), n.toNat = k →
    ClockReplaySafe (Input.skipAccounts cur n)
  | 0, cur, n, hk => by
    have h0 : n = 0 := UInt64.toNat_inj.mp hk
    subst h0
    rw [Input.skipAccounts]
    simp only [↓reduceDIte]
    exact cr_pure _
  | k + 1, cur, n, hk => by
    have hNz : ¬ n = 0 := fun h => by simp [h] at hk
    rw [Input.skipAccounts]
    simp only [hNz, ↓reduceDIte]
    exact cr_bind (cr_nextCursor _) fun nxt =>
      cr_skipAccs k nxt (n - 1) (by
        have h1Nat : (1 : UInt64).toNat = 1 := rfl
        have h1 : (1 : UInt64).toNat ≤ n.toNat := by omega
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)]
        omega)

theorem cr_parse7Trail (input : Ptr) (e : UInt64) : ClockReplaySafe (parseStrict7Trail input e) := by
  unfold parseStrict7Trail Input.numAccounts Input.firstAccount
  have h1 := cr_nextCursor
  have h2 := cr_reqNonDup
  have h3 (cur : AccountView) (n : UInt64) := cr_skipAccs n.toNat cur n rfl
  cr_go
  all_goals with_reducible first
    | exact h1 _
    | exact h2 _ _
    | exact h3 _ _

theorem cr_ownedMagic (a : AccountView) (p sz : UInt64) (mag : UInt32) (e : UInt64) :
    ClockReplaySafe (checkOwnedMagic a p sz mag e) := by
  unfold checkOwnedMagic checkOwned checkMagic AccountView.dataLen AccountView.readDataU32
  have h := cr_reqKeyEq
  cr_go
  all_goals with_reducible exact h _ _ _

theorem cr_checkTokenProg (t : AccountView) : ClockReplaySafe (Kernels.checkTokenProg t) := by
  unfold Kernels.checkTokenProg LeanSVM.Token2022.checkTokenOr2022ProgWithErr
    LeanSVM.Token2022.keyIsSplToken LeanSVM.Token2022.keyIsToken2022
  cr_go

theorem cr_checkVaultMint (d : Ptr) (m v t : AccountView) :
    ClockReplaySafe (Kernels.checkDexVaultAndMint d m v t) := by
  unfold Kernels.checkDexVaultAndMint
  have h1 := cr_reqNonDup
  have h2 := cr_reqKeyEq
  have h3 := cr_checkTokenProg
  cr_go
  all_goals with_reducible first
    | exact h1 _ _
    | exact h2 _ _ _
    | exact h3 _

theorem cr_checkedSub (a b e : UInt64) : ClockReplaySafe (checkedSub64 a b e) := by
  unfold checkedSub64
  cr_go

theorem cr_checkedAdd (a b : UInt64) : ClockReplaySafe (checkedAdd64 a b) := by
  unfold checkedAdd64
  cr_go

theorem cr_subAt (p off d e : UInt64) : ClockReplaySafe (subU64At p off d e) := by
  unfold subU64At
  have h := cr_checkedSub
  cr_go
  all_goals with_reducible exact h _ _ _

theorem cr_xferSigned (tok src m dst auth amt : UInt64) (dec : UInt8) (tag : UInt32) (kp : Ptr) (bump : UInt8) :
    ClockReplaySafe (CPI.tokenTransferCheckedSigned tok src m dst auth amt dec tag kp bump) := by
  unfold CPI.tokenTransferCheckedSigned
  cr_go
  all_goals exact cr_execXfer ..

theorem cr_rawStoreU64 (p v : UInt64) : ClockReplaySafe (rawStoreU64 p v) :=
  ⟨fun s1 s2 _ _ hEq hRun => by
    unfold rawStoreU64 at hRun ⊢
    cases hRun
    obtain ⟨⟨hMem, h2⟩, hC⟩ := hEq
    refine ⟨s2.writeU64 p v, rfl, ⟨?_, h2⟩, hC⟩
    dsimp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]
    rw [hMem]⟩

theorem cr_mulDiv (a b d : UInt64) : ClockReplaySafe (LeanSVM.Math.mulDiv64 a b d) := by
  unfold LeanSVM.Math.mulDiv64
  repeat' cr_step
  cr_delta
  dsimp only
  have h := cr_rawStoreU64
  repeat' cr_step
  all_goals with_reducible exact h _ _

theorem cr_mulDivCeil (a b d : UInt64) : ClockReplaySafe (LeanSVM.Math.mulDiv64Ceil a b d) := by
  unfold LeanSVM.Math.mulDiv64Ceil
  have h1 := cr_mulDiv
  have h2 := cr_checkedAdd
  cr_go
  all_goals with_reducible first
    | exact h1 _ _ _
    | exact h2 _ _

theorem cr_marginAdl (e oi raw mp bps fl : UInt64) :
    ClockReplaySafe (computeMarginWithAdlFloor e oi raw mp bps fl) := by
  unfold computeMarginWithAdlFloor computeMarginReq
  have h1 := cr_mulDivCeil
  have h2 := cr_checkedAdd
  cr_go
  all_goals with_reducible first
    | exact h1 _ _ _
    | exact h2 _ _

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdrawCalleeAux."
end Percolator.Verify.AbstractVaultLinkedWithdrawCalleeAux
