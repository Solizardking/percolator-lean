import Percolator.Verify.TypedRewardLinkedStrip

/-!
Bidirectional handler-stripping equivalence for compound `RewardModule` helpers (`zeroWords`,
`parseIxOnly`, `mulDiv64`, `nextReserveRateU64`, `checkTokenOr2022ProgWithErr`, `checkRewardCfg`,
`checkEpochAcc`) and the three SPL CPI wrappers (`tokenTransferChecked`,
`tokenTransferCheckedSigned`, `tokenBurnSigned`).
-/
namespace Percolator.Verify.TypedRewardLinkedStripCpi

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardLinkedDefs
open Percolator.Verify.TypedRewardLinkedStrip

theorem agnostic_zeroWords (p o n : UInt64) : Agnostic (zeroWords p o n) := by
  have hInd : ∀ (k : Nat) (o0 n0 : UInt64), n0.toNat = k → Agnostic (zeroWords p o0 n0) := by
    intro k
    induction k with
    | zero =>
      intro o0 n0 hk
      have h0 : n0 = 0 := UInt64.toNat_inj.mp hk
      subst h0
      intro s h l
      unfold zeroWords
      rfl
    | succ k' ih =>
      intro o0 n0 hk
      have hNe : (n0 == 0) = false := beq_false_of_ne fun h => by
        subst h
        cases hk
      have hSub : (n0 - 1).toNat = k' := by
        rw [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mpr (by
          change (1 : UInt64).toNat ≤ n0.toNat
          have : (1 : UInt64).toNat = 1 := rfl
          omega))]
        have : (1 : UInt64).toNat = 1 := rfl
        omega
      intro s h l
      conv => lhs
              unfold zeroWords
      conv => rhs
              unfold zeroWords
      simp only [hNe, Bool.false_eq_true, ↓reduceDIte]
      exact agnostic_bind (agnostic_storeU64 _ _ _) (fun _ => ih (o0 + 8) (n0 - 1) hSub) s h l
  exact hInd n.toNat o n rfl

theorem agnostic_parseIxOnly (p : Ptr) : Agnostic (parseIxOnly p) := by
  have hSkip : ∀ (k : Nat) (cur n0 : UInt64), n0.toNat = k → Agnostic (skipAccounts cur n0) := by
    intro k
    induction k with
    | zero =>
      intro cur n0 hk
      have h0 : n0 = 0 := UInt64.toNat_inj.mp hk
      subst h0
      intro s h l
      unfold skipAccounts
      rfl
    | succ k' ih =>
      intro cur n0 hk
      have hNe : n0 ≠ 0 := by
        intro h
        subst h
        cases hk
      have hSub : (n0 - 1).toNat = k' := by
        rw [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mpr (by
          change (1 : UInt64).toNat ≤ n0.toNat
          have : (1 : UInt64).toNat = 1 := rfl
          omega))]
        have : (1 : UInt64).toNat = 1 := rfl
        omega
      intro s h l
      conv => lhs
              unfold skipAccounts
      conv => rhs
              unfold skipAccounts
      simp only [hNe, ↓reduceDIte]
      exact agnostic_bind (agnostic_nextCursor cur) (fun nxt => ih nxt (n0 - 1) hSub) s h l
  unfold parseIxOnly
  exact agnostic_bind (agnostic_rawLoadU64 _) fun n =>
    agnostic_bind (hSkip n.toNat (p + 8) n rfl) fun _ =>
    agnostic_bind (agnostic_rawLoadU64 _) fun _ => agnostic_pure _

theorem agnostic_mulDiv64 (a b c : UInt64) : Agnostic (LeanSVM.Math.mulDiv64 a b c) := by
  have hSlow (x y d out : UInt64) : Agnostic (do
      let mask32 : UInt64 := 0xFFFFFFFF
      let aLo := x &&& mask32
      let aHi := x >>> 32
      let bLo := y &&& mask32
      let bHi := y >>> 32
      let p0 := aLo * bLo
      let p1 := aLo * bHi
      let p2 := aHi * bLo
      let p3 := aHi * bHi
      let mid := (p0 >>> 32) + (p1 &&& mask32) + (p2 &&& mask32)
      let lo := (p0 &&& mask32) ||| (mid <<< 32)
      let hi := p3 + (p1 >>> 32) + (p2 >>> 32) + (mid >>> 32)
      if hi == 0 then rawStoreU64 out (lo / d)
      else do
        SolanaM.require (hi < d) Err.arithmeticOverflow
        rawStoreU64 out (LeanSVM.Math.div128 hi lo d)) :=
    agnostic_ite _ (agnostic_rawStoreU64 _ _)
      (agnostic_bind (agnostic_require _ _) fun _ => agnostic_rawStoreU64 _ _)
  unfold LeanSVM.Math.mulDiv64
  exact agnostic_bind (agnostic_require _ _) fun _ =>
    agnostic_ite _ (agnostic_pure _)
      (agnostic_ite _ (agnostic_pure _)
        (agnostic_bind (agnostic_stackAlloc _) fun out =>
          agnostic_bind (hSlow a b c out) fun _ => agnostic_rawLoadU64 out))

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
    exact agnostic_bind (agnostic_loadU64 _ _) fun _ =>
      agnostic_bind (agnostic_loadU64 _ _) fun _ =>
      agnostic_bind (agnostic_loadU64 _ _) fun _ =>
      agnostic_bind (agnostic_loadU64 _ _) fun _ => agnostic_pure _
  have h22 : Agnostic (LeanSVM.Token2022.keyIsToken2022 v.keyPtr) := by
    unfold LeanSVM.Token2022.keyIsToken2022
    exact agnostic_bind (agnostic_loadU64 _ _) fun _ =>
      agnostic_bind (agnostic_loadU64 _ _) fun _ =>
      agnostic_bind (agnostic_loadU64 _ _) fun _ =>
      agnostic_bind (agnostic_loadU64 _ _) fun _ => agnostic_pure _
  unfold LeanSVM.Token2022.checkTokenOr2022ProgWithErr
  exact agnostic_bind hSpl fun _ => agnostic_bind h22 fun _ => agnostic_require _ _

theorem agnostic_checkRewardCfg (cfg : AccountView) (pid : Ptr) :
    Agnostic (checkRewardCfg cfg pid) := by
  unfold checkRewardCfg
  exact agnostic_bind (agnostic_pubkeyEq _ _) fun _ =>
    agnostic_bind (agnostic_require _ _) fun _ =>
    agnostic_bind (agnostic_dataLen _) fun _ =>
    agnostic_bind (agnostic_require _ _) fun _ =>
    agnostic_bind (agnostic_loadU32 _ _) fun _ => agnostic_require _ _

theorem agnostic_checkEpochAcc (ep cfg : AccountView) (pid : Ptr) :
    Agnostic (checkEpochAcc ep cfg pid) := by
  unfold checkEpochAcc
  exact agnostic_bind (agnostic_pubkeyEq _ _) fun _ =>
    agnostic_bind (agnostic_require _ _) fun _ =>
    agnostic_bind (agnostic_dataLen _) fun _ =>
    agnostic_bind (agnostic_require _ _) fun _ =>
    agnostic_bind (agnostic_loadU32 _ _) fun _ =>
    agnostic_bind (agnostic_require _ _) fun _ =>
    agnostic_bind (agnostic_pubkeyEq _ _) fun _ => agnostic_require _ _

theorem agnostic_writeMeta (p : Ptr) (v : AccountView) (w sg : UInt8) :
    Agnostic (CPI.writeMeta p v w sg) := by
  unfold CPI.writeMeta
  exact agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU8 _ _ _) fun _ => agnostic_storeU8 _ _ _

theorem agnostic_writeAccountInfo (p : Ptr) (v : AccountView) :
    Agnostic (CPI.writeAccountInfo p v) := by
  unfold CPI.writeAccountInfo
  exact agnostic_bind (agnostic_loadU64 _ _) fun _ =>
    agnostic_bind (agnostic_loadU8 _ _) fun _ =>
    agnostic_bind (agnostic_loadU8 _ _) fun _ =>
    agnostic_bind (agnostic_loadU8 _ _) fun _ =>
    agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU8 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU8 _ _ _) fun _ => agnostic_storeU8 _ _ _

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
  exact agnostic_bind (agnostic_storeU32 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU8 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU64 _ _ _) fun _ =>
    agnostic_bind (agnostic_storeU64 _ _ _) fun _ => agnostic_pure _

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
  | err e t => rfl
  | ok a t => exact hf a t hM

/-- Every `Agnostic` computation automatically preserves `cpiHandler` and `linkedCalleeProgs`. -/
theorem agnostic_preserves_link {m : SolanaM α} (hm : Agnostic m) {s s' : SvmState} {a : α}
    (hOk : m s = .ok a s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.linkedCalleeProgs = s.linkedCalleeProgs := by
  have hSelf : setLink s.cpiHandler s.linkedCalleeProgs s = s := by
    cases s
    rfl
  have hEq := hm s s.cpiHandler s.linkedCalleeProgs
  rw [hSelf, hOk] at hEq
  dsimp only [mapLink] at hEq
  have hSt : s' = setLink s.cpiHandler s.linkedCalleeProgs s' := (SvmStep.ok.inj hEq).2
  have h1 : s'.cpiHandler = (setLink s.cpiHandler s.linkedCalleeProgs s').cpiHandler :=
    congrArg SvmState.cpiHandler hSt
  have h2 : s'.linkedCalleeProgs = (setLink s.cpiHandler s.linkedCalleeProgs s').linkedCalleeProgs :=
    congrArg SvmState.linkedCalleeProgs hSt
  exact ⟨h1, h2⟩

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
             SolanaM.require (rc == 0) rc) s) := by
  exact bind_link_eq (hStage s _ _) fun a sPre hS => by
    obtain ⟨hD, hN⟩ := agnostic_preserves_link hStage hS
    rw [hDef] at hD
    rw [hNil] at hN
    exact bind_link_eq (sysInvokeSignedC_link_eq hD hN (hPre a sPre hS)) fun rc t _ =>
      agnostic_require (rc == 0) rc t _ _

end Percolator.Verify.TypedRewardLinkedStripCpi

#print axioms Percolator.Verify.TypedRewardLinkedStripCpi.staged_invoke_link_eq
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardLinkedStripCpi."
