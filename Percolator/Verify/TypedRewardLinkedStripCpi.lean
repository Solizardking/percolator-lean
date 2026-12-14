import Percolator.Verify.TypedRewardLinkedStrip

/-!
Bidirectional handler-stripping equivalence for compound `RewardModule` helpers (`zeroWords`,
`parseIxOnly`, `mulDiv64`, `nextReserveRateU64`, `checkTokenOr2022ProgWithErr`, `checkRewardCfg`,
`checkEpochAcc`) and the three SPL CPI wrappers (`tokenTransferChecked`,
`tokenTransferCheckedSigned`, `tokenBurnSigned`), backed by `LeanSVM.Verify.LinkedCpiAuto`.
-/
namespace Percolator.Verify.TypedRewardLinkedStripCpi

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.LinkedCpiAuto
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardLinkedDefs
open Percolator.Verify.TypedRewardLinkedStrip

theorem agnostic_zeroWords (p o n : UInt64) : Agnostic (zeroWords p o n) :=
  agnostic_of_swapCpiFree (SwapCpiFree.zeroWords p o n)

theorem agnostic_parseIxOnly (p : Ptr) : Agnostic (parseIxOnly p) :=
  agnostic_of_swapCpiFree (SwapCpiFree.parseIxOnly p)

theorem agnostic_mulDiv64 (a b c : UInt64) : Agnostic (LeanSVM.Math.mulDiv64 a b c) :=
  agnostic_of_swapCpiFree (SwapCpiFree.mulDiv64 a b c)

theorem agnostic_nextReserveRateU64 (a b c d : UInt64) :
    Agnostic (nextReserveRateU64 a b c d) := by
  unfold nextReserveRateU64
  exact agnostic_ite _
    (agnostic_ite _ (agnostic_pure _)
      (agnostic_bind (agnostic_mulDiv64 _ _ _) fun _ => agnostic_pure _))
    (agnostic_ite _ (agnostic_ite _ (agnostic_pure _) (agnostic_ite _ (agnostic_pure _) (agnostic_pure _)))
      (agnostic_pure _))

theorem agnostic_checkTokenOr2022 (v : AccountView) (e : UInt64) :
    Agnostic (LeanSVM.Token2022.checkTokenOr2022ProgWithErr v e) := by
  have hSpl : Agnostic (LeanSVM.Token2022.keyIsSplToken v.keyPtr) := by
    unfold LeanSVM.Token2022.keyIsSplToken
    exact agnostic_bind (agnostic_loadU64 _ _) fun _ => agnostic_bind (agnostic_loadU64 _ _) fun _ =>
      agnostic_bind (agnostic_loadU64 _ _) fun _ => agnostic_bind (agnostic_loadU64 _ _) fun _ =>
      agnostic_pure _
  have h22 : Agnostic (LeanSVM.Token2022.keyIsToken2022 v.keyPtr) := by
    unfold LeanSVM.Token2022.keyIsToken2022
    exact agnostic_bind (agnostic_loadU64 _ _) fun _ => agnostic_bind (agnostic_loadU64 _ _) fun _ =>
      agnostic_bind (agnostic_loadU64 _ _) fun _ => agnostic_bind (agnostic_loadU64 _ _) fun _ =>
      agnostic_pure _
  unfold LeanSVM.Token2022.checkTokenOr2022ProgWithErr
  exact agnostic_bind hSpl fun _ => agnostic_bind h22 fun _ => agnostic_require _ _

theorem agnostic_checkRewardCfg (cfg : AccountView) (pid : Ptr) :
    Agnostic (checkRewardCfg cfg pid) := by
  unfold checkRewardCfg
  exact agnostic_bind (agnostic_pubkeyEq _ _) fun _ => agnostic_bind (agnostic_require _ _) fun _ =>
    agnostic_bind (agnostic_dataLen _) fun _ => agnostic_bind (agnostic_require _ _) fun _ =>
    agnostic_bind (agnostic_loadU32 _ _) fun _ => agnostic_require _ _

theorem agnostic_checkEpochAcc (ep cfg : AccountView) (pid : Ptr) :
    Agnostic (checkEpochAcc ep cfg pid) := by
  unfold checkEpochAcc
  exact agnostic_bind (agnostic_pubkeyEq _ _) fun _ => agnostic_bind (agnostic_require _ _) fun _ =>
    agnostic_bind (agnostic_dataLen _) fun _ => agnostic_bind (agnostic_require _ _) fun _ =>
    agnostic_bind (agnostic_loadU32 _ _) fun _ => agnostic_bind (agnostic_require _ _) fun _ =>
    agnostic_bind (agnostic_pubkeyEq _ _) fun _ => agnostic_require _ _

theorem agnostic_writeMeta (p : Ptr) (v : AccountView) (w sg : UInt8) :
    Agnostic (CPI.writeMeta p v w sg) := by
  unfold CPI.writeMeta
  exact agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU8 _ _ _) fun _ => agnostic_storeU8 _ _ _

theorem agnostic_writeAccountInfo (p : Ptr) (v : AccountView) :
    Agnostic (CPI.writeAccountInfo p v) := by
  unfold CPI.writeAccountInfo
  exact agnostic_bind (agnostic_loadU64 _ _) fun _ => agnostic_bind (agnostic_loadU8 _ _) fun _ =>
    agnostic_bind (agnostic_loadU8 _ _) fun _ => agnostic_bind (agnostic_loadU8 _ _) fun _ =>
    agnostic_bind (agnostic_storeU64 _ _ _) fun _ => agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU64 _ _ _) fun _ => agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU64 _ _ _) fun _ => agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU8 _ _ _) fun _ => agnostic_bind (agnostic_storeU8 _ _ _) fun _ =>
    agnostic_storeU8 _ _ _

theorem agnostic_writeInstruction (p kp mp ml dp dl : Ptr) :
    Agnostic (CPI.writeInstruction p kp mp ml dp dl) := by
  unfold CPI.writeInstruction
  exact agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU64 _ _ _) fun _ => agnostic_storeU64 _ _ _

theorem agnostic_writePdaSigner3 (p : Ptr) (t : UInt32) (k : Ptr) (b : UInt8) :
    Agnostic (CPI.writePdaSigner3 p t k b) := by
  unfold CPI.writePdaSigner3
  exact agnostic_bind (agnostic_storeU32 _ _ _) fun _ => agnostic_bind (agnostic_storeU8 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU64 _ _ _) fun _ => agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU64 _ _ _) fun _ => agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU64 _ _ _) fun _ => agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU64 _ _ _) fun _ => agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
    agnostic_pure _

/-- General bind-combinator for link-equivalence when `m` and `f` commute with `setLink` along the
    reachable post-state of `m s`. -/
theorem bind_link_eq {h : VerifyCpiHandler} {l : List (List UInt8)} {s : SvmState}
    {m : SolanaM α} {f : α → SolanaM β}
    (hm : m (setLink h l s) = mapLink h l (m s))
    (hf : ∀ a s', m s = .ok a s' → f a (setLink h l s') = mapLink h l (f a s')) :
    (m >>= f) (setLink h l s) = mapLink h l ((m >>= f) s) := by
  change (match m (setLink h l s) with | .ok a s' => f a s' | .err e s' => .err e s') =
    mapLink h l (match m s with | .ok a s' => f a s' | .err e s' => .err e s')
  rw [hm]
  cases hM : m s with
  | err _ _ => rfl
  | ok a t => exact hf a t hM

/-- Every `Agnostic` computation automatically preserves `cpiHandler` and `linkedCalleeProgs`. -/
theorem agnostic_preserves_link {m : SolanaM α} (hm : Agnostic m) {s s' : SvmState} {a : α}
    (hOk : m s = .ok a s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.linkedCalleeProgs = s.linkedCalleeProgs :=
  (swapCpiFree_of_agnostic hm).preserves_cfg hOk

/-- General bind-combinator for a single non-Core `sysInvokeSignedC` preceded by an `Agnostic`
staging block and followed by `SolanaM.require (rc == 0) rc`. -/
theorem staged_invoke_link_eq {coreProgId : Pubkey} {s : SvmState} {α : Type}
    {stage : SolanaM α} {args : α → Ptr × Ptr × UInt64 × Ptr × UInt64}
    (hStage : Agnostic stage)
    (hDef : s.cpiHandler = defaultCpiHandler) (hNil : s.linkedCalleeProgs = [])
    (hPre : ∀ a sPre, stage s = .ok a sPre →
      readPubkey sPre (sPre.readU64 (args a).1) ≠ coreProgId) :
    (do let a ← stage
        let p := args a
        let rc ← sysInvokeSignedC p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
        SolanaM.require (rc == 0) rc) (addLink coreProgId s) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        ((do let a ← stage
             let p := args a
             let rc ← sysInvokeSignedC p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
             SolanaM.require (rc == 0) rc) s) :=
  bind_link_eq (hStage s _ _) fun a sPre hS => by
    obtain ⟨hD, hN⟩ := agnostic_preserves_link hStage hS
    rw [hDef] at hD
    rw [hNil] at hN
    exact bind_link_eq (sysInvokeSignedC_link_eq hD hN (hPre a sPre hS)) fun rc t _ =>
      agnostic_require (rc == 0) rc t _ _

end Percolator.Verify.TypedRewardLinkedStripCpi

#print axioms Percolator.Verify.TypedRewardLinkedStripCpi.staged_invoke_link_eq
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardLinkedStripCpi."
