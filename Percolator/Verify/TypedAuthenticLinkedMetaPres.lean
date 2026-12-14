import Percolator.Verify.TypedAuthenticLinkedCpiPost
import Percolator.Verify.TypedAuthenticLinkedStageWd
import Percolator.Verify.TypedAuthenticModuleWithdrawStage

/-!
`LinkedMetaPres` (`cpiHandler`, `linkedCalleeProgs`, `txDataAllocated`, `callerSlotPrivileges`
preservation across CPI-free `InsuranceModule` stages) and `dispatch_linked_op_run`.
-/
namespace Percolator.Verify.TypedAuthenticLinkedMetaPres

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedAuthenticCoreReplayPrims Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.TypedAuthenticModuleDepositStage Percolator.Verify.TypedAuthenticModuleWithdrawStage

def LinkedMetaEq (s t : SvmState) : Prop :=
  t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs ∧
    t.txDataAllocated = s.txDataAllocated ∧ t.callerSlotPrivileges = s.callerSlotPrivileges

theorem LinkedMetaEq.refl (s : SvmState) : LinkedMetaEq s s := ⟨rfl, rfl, rfl, rfl⟩

theorem LinkedMetaEq.trans {s t u : SvmState} (h1 : LinkedMetaEq s t) (h2 : LinkedMetaEq t u) :
    LinkedMetaEq s u :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

def LinkedMetaPres {α : Type} (m : SolanaM α) : Prop :=
  ∀ s r t, m s = .ok r t → LinkedMetaEq s t

theorem LinkedMetaPres.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : LinkedMetaPres m) (hf : ∀ a, LinkedMetaPres (f a)) : LinkedMetaPres (m >>= f) := by
  intro s r t h
  obtain ⟨a, mid, h1, h2⟩ := (bind_ok_iff ..).mp h
  exact (hm s a mid h1).trans (hf a mid r t h2)

theorem LinkedMetaPres.of_pureM {α : Type} {m : SolanaM α} (hp : PureM m) : LinkedMetaPres m := by
  intro s r t h
  have hEq : t = s := hp s r t h
  subst hEq
  exact .refl t

theorem LinkedMetaPres.ite {α : Type} (c : Prop) [Decidable c] {a b : SolanaM α}
    (ha : LinkedMetaPres a) (hb : LinkedMetaPres b) : LinkedMetaPres (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem LinkedMetaPres.cond {α : Type} (b : Bool) {t f : SolanaM α}
    (ht : LinkedMetaPres t) (hf : LinkedMetaPres f) : LinkedMetaPres (cond b t f) := by
  cases b
  · exact hf
  · exact ht

theorem LinkedMetaPres.storeU64 (p off v : UInt64) : LinkedMetaPres (storeU64 p off v) := fun s _ t h => by
  cases h
  exact .refl s

theorem LinkedMetaPres.storeU32 (p off : UInt64) (v : UInt32) : LinkedMetaPres (storeU32 p off v) :=
  fun s _ t h => by
    cases h
    exact .refl s

theorem LinkedMetaPres.stackAlloc (n : UInt64) : LinkedMetaPres (stackAlloc n) := fun s _ t h => by
  cases h
  exact .refl s

theorem LinkedMetaPres.pubkeyCopy (d src : Ptr) : LinkedMetaPres (LeanSVM.pubkeyCopy d src) :=
  fun st _ t h => by
    unfold LeanSVM.pubkeyCopy at h
    simp only [Bind.bind, SolanaM.bind, rawLoadU64, rawStoreU64] at h
    cases h
    exact .refl st

theorem LinkedMetaPres.zeroWords (base off count : Ptr) : LinkedMetaPres (CPI.zeroWords base off count) := by
  induction off, count using CPI.zeroWords.induct with
  | case1 off n hn =>
    rw [CPI.zeroWords, dite_eq_left hn]
    exact fun s _ t h => by
      cases h
      exact .refl s
  | case2 off n hn ih =>
    rw [CPI.zeroWords, dite_eq_right hn]
    exact (LinkedMetaPres.storeU64 _ _ _).bind fun _ => ih

theorem LinkedMetaPres.getClockSlot : LinkedMetaPres InsuranceModule.getClockSlot := by
  intro s r t h
  unfold InsuranceModule.getClockSlot at h
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, h3, h⟩ := (bind_ok_iff ..).mp h
  have e1 : LinkedMetaEq s s1 := by
    cases h1
    exact .refl _
  have e2 : LinkedMetaEq s1 s2 := by
    unfold LeanSVM.sysGetClock at h2
    split at h2
    · cases h2
      exact .refl _
    · split at h2
      · cases h2
      · cases h2
        exact .refl _
  have e3 : LinkedMetaEq s2 s3 := by
    have hEq := PureM.require _ _ s2 _ s3 h3
    subst hEq
    exact .refl _
  have e4 : LinkedMetaEq s3 t := by
    have hEq := PureM.loadU64 _ _ s3 _ t h
    subst hEq
    exact .refl _
  exact e1.trans (e2.trans (e3.trans e4))

theorem LinkedMetaPres.mulDiv64 (a b c : UInt64) : LinkedMetaPres (LeanSVM.Math.mulDiv64 a b c) := by
  intro s r t h
  rcases mulDiv64_state_eq a b c r s t h with rfl | rfl
  · exact .refl _
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem linkedMeta_depPreInit (kind : UInt8) (input : Ptr) : LinkedMetaPres (depPreInit kind input) := by
  unfold depPreInit InsuranceModule.requireNonDup checkInsPool depositNav requireMarketId
    LeanSVM.Token2022.checkTokenOr2022ProgWithErr
  repeat' with_reducible first
    | exact LinkedMetaPres.of_pureM SvmPeel.PureOp.pureM
    | exact LinkedMetaPres.mulDiv64 _ _ _
    | exact LinkedMetaPres.getClockSlot
    | apply LinkedMetaPres.bind
    | apply LinkedMetaPres.ite
    | apply LinkedMetaPres.cond
    | intro _

theorem linkedMeta_depInitReceipt (r p o : AccountView) : LinkedMetaPres (depInitReceipt r p o) := by
  unfold depInitReceipt
  repeat' with_reducible first
    | exact LinkedMetaPres.of_pureM SvmPeel.PureOp.pureM
    | exact LinkedMetaPres.zeroWords _ _ _
    | exact LinkedMetaPres.storeU32 _ _ _
    | exact LinkedMetaPres.pubkeyCopy _ _
    | apply LinkedMetaPres.bind
    | apply LinkedMetaPres.ite
    | intro _

theorem linkedMeta_depWrites (a : InsLiquidityAccounts) (m n : UInt64) : LinkedMetaPres (depWrites a m n) := by
  unfold depWrites
  repeat' with_reducible first
    | exact LinkedMetaPres.of_pureM SvmPeel.PureOp.pureM
    | exact LinkedMetaPres.getClockSlot
    | exact LinkedMetaPres.storeU64 _ _ _
    | exact LinkedMetaPres.storeU32 _ _ _
    | exact LinkedMetaPres.stackAlloc _
    | apply LinkedMetaPres.bind
    | intro _

theorem linkedMeta_wdPreWrites (kind : UInt8) (input : Ptr) : LinkedMetaPres (wdPreWrites kind input) := by
  unfold wdPreWrites InsuranceModule.requireNonDup checkInsPool exitCapLimit
  repeat' with_reducible first
    | exact LinkedMetaPres.of_pureM SvmPeel.PureOp.pureM
    | exact LinkedMetaPres.mulDiv64 _ _ _
    | exact LinkedMetaPres.getClockSlot
    | apply LinkedMetaPres.bind
    | apply LinkedMetaPres.ite
    | apply LinkedMetaPres.cond
    | intro _

theorem linkedMeta_wdBurnWrites (a : InsLiquidityAccounts) (b c t d k : UInt64) :
    LinkedMetaPres (wdBurnWrites a b c t d k) := by
  unfold wdBurnWrites commitExitQueue
  repeat' with_reducible first
    | exact LinkedMetaPres.of_pureM SvmPeel.PureOp.pureM
    | exact LinkedMetaPres.storeU64 _ _ _
    | apply LinkedMetaPres.bind
    | apply LinkedMetaPres.ite
    | intro _

theorem linkedMeta_wdCpiPrep (a : InsLiquidityAccounts) : LinkedMetaPres (wdCpiPrep a) := by
  unfold wdCpiPrep LeanSVM.Token2022.checkTokenOr2022ProgWithErr
  repeat' with_reducible first
    | exact LinkedMetaPres.of_pureM SvmPeel.PureOp.pureM
    | exact LinkedMetaPres.storeU64 _ _ _
    | exact LinkedMetaPres.stackAlloc _
    | apply LinkedMetaPres.bind
    | intro _

theorem dispatch_linked_op_run {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId coreId : Pubkey} {hCpi : VerifyCpiHandler} {t : SvmState} {op : UInt8}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = op)
    (hDisp : InsuranceModule.dispatch ACC_MEM_LO
      (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) = .ok () t) :
    let s := serializeLinkedCoreTx coreId c metas sg ix modId hCpi
    (op = 1 → handleDeposit ACC_MEM_LO s = .ok () t) ∧
    (op = 2 → handleWithdraw ACC_MEM_LO s = .ok () t) := by
  intro s
  have hv := serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix modId hCpi bounds
  have hP := hv.parseIxOnly_valid
  have hIxLt : ix.size < 2 ^ 64 := by
    have := bounds.2.2
    omega
  have hLenNat : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt]
  have h1Nat : (1 : UInt64).toNat = 1 := rfl
  have hRd0 : s.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + 0) = op := by
    have hr := ChainLiveness.serializeTx_ix_readU8 c metas sg ix modId bounds 0 hLen
    rw [show UInt64.ofNat 0 = 0 from rfl] at hr
    exact hr.trans hOp
  have hStep : (if (op == 0) = true then handleInitPool ACC_MEM_LO
      else if (op == 1) = true then handleDeposit ACC_MEM_LO
      else if (op == 2) = true then handleWithdraw ACC_MEM_LO
      else if (op == 3) = true then handleCloseReceipt ACC_MEM_LO
      else if (op == 4) = true then handleRequestWithdraw ACC_MEM_LO
      else if (op == 5) = true then handleCancelWithdraw ACC_MEM_LO
      else SolanaM.fail PErr.invalidInstruction) s = .ok () t := by
    unfold InsuranceModule.dispatch at hDisp
    obtain ⟨⟨n, a0, slice, pid⟩, s1, hP1, hRest⟩ := (bind_ok_iff ..).mp hDisp
    have hInj := SvmStep.ok.inj (hP1.symm.trans hP)
    cases hInj.1
    cases hInj.2
    obtain ⟨⟨⟩, s2, hReq, hRest⟩ := (bind_ok_iff ..).mp hRest
    have hc : decide ((UInt64.ofNat ix.size) ≥ 1) = true :=
      decide_eq_true (UInt64.le_iff_toNat_le.mpr (by omega))
    unfold SolanaM.require at hReq
    simp only [hc, ↓reduceIte, SolanaM.pure] at hReq
    cases hReq
    obtain ⟨op0, s3, hLd, hRest⟩ := (bind_ok_iff ..).mp hRest
    have hInj2 := SvmStep.ok.inj hLd
    cases hInj2.1
    cases hInj2.2
    rw [hRd0] at hRest
    exact hRest
  refine ⟨fun h1 => ?_, fun h2 => ?_⟩
  · subst h1
    simpa only [show ((1 : UInt8) == 0) = false from by decide,
      show ((1 : UInt8) == 1) = true from by decide, Bool.false_eq_true, ↓reduceIte] using hStep
  · subst h2
    simpa only [show ((2 : UInt8) == 0) = false from by decide,
      show ((2 : UInt8) == 1) = false from by decide,
      show ((2 : UInt8) == 2) = true from by decide, Bool.false_eq_true, ↓reduceIte] using hStep

theorem log64_mem_eq {a b c d e : UInt64} {s t : SvmState} (h : log64 a b c d e s = .ok () t) :
    t.mem = s.mem := by
  cases h
  rfl

#print axioms linkedMeta_depPreInit
#print axioms linkedMeta_depInitReceipt
#print axioms linkedMeta_depWrites
#print axioms linkedMeta_wdPreWrites
#print axioms linkedMeta_wdBurnWrites
#print axioms linkedMeta_wdCpiPrep
#print axioms dispatch_linked_op_run
#print axioms log64_mem_eq
end Percolator.Verify.TypedAuthenticLinkedMetaPres
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticLinkedMetaPres."
