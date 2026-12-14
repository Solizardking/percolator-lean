import Percolator.Verify.TypedAuthenticLinkedMetaPres

/-!
`SwapCpiFree` combinator library: proves that CPI-free `SolanaM` operations (including
`handleCloseReceipt`, `handleRequestWithdraw`, `handleCancelWithdraw`, `peekPoolKind`, and the
pure setup/finalization fragments of `handleInitPool`) preserve `.ok` results identically when
swapping `cpiHandler` and `linkedCalleeProgs`.
-/
namespace Percolator.Verify.TypedInsNoDilutionSwap

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.CPI LeanSVM.Math
open Percolator Percolator.InsuranceModule

/-- A CPI-free `SolanaM` action whose `.ok` runs are invariant under swapping `cpiHandler` and
`linkedCalleeProgs`. -/
structure SwapCpiFree {α : Type} (m : SolanaM α) : Prop where
  swap : ∀ (h2 : VerifyCpiHandler) (lp2 : List (List UInt8)) (s s' : SvmState) (a : α),
    m s = .ok a s' →
    m { s with cpiHandler := h2, linkedCalleeProgs := lp2 } =
      .ok a { s' with cpiHandler := h2, linkedCalleeProgs := lp2 }

private theorem scf_of_eq {α : Type} {f : SvmState → α} {g : SvmState → SvmState}
    (hg : ∀ h2 lp2 s, g { s with cpiHandler := h2, linkedCalleeProgs := lp2 } =
      { g s with cpiHandler := h2, linkedCalleeProgs := lp2 })
    (hf : ∀ h2 lp2 s, f { s with cpiHandler := h2, linkedCalleeProgs := lp2 } = f s) :
    SwapCpiFree (fun s => .ok (f s) (g s)) :=
  ⟨fun h2 lp2 s s' a h => by
    have ⟨ha, hs⟩ := SvmStep.ok.inj h
    subst ha
    subst hs
    rw [hf, hg]⟩

theorem scf_pure {α : Type} (v : α) : SwapCpiFree (Pure.pure v : SolanaM α) :=
  scf_of_eq (fun _ _ _ => rfl) (fun _ _ _ => rfl)
theorem scf_fail {α : Type} (e : UInt64) : SwapCpiFree (SolanaM.fail e : SolanaM α) :=
  ⟨fun _ _ _ _ _ h => by cases h⟩
theorem scf_require (c : Bool) (e : UInt64) : SwapCpiFree (SolanaM.require c e) :=
  ⟨fun _ _ _ _ _ h => by
    unfold SolanaM.require at h ⊢
    cases c
    · cases h
    · cases h
      rfl⟩
theorem scf_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : SwapCpiFree m) (hf : ∀ a, SwapCpiFree (f a)) : SwapCpiFree (m >>= f) :=
  ⟨fun h2 lp2 s s'' b h => by
    obtain ⟨a, s1, h1, h2'⟩ := (bind_ok_iff m f b s s'').mp h
    exact (bind_ok_iff ..).mpr ⟨a, { s1 with cpiHandler := h2, linkedCalleeProgs := lp2 },
      hm.swap h2 lp2 s s1 a h1, (hf a).swap h2 lp2 s1 s'' b h2'⟩⟩
theorem scf_ite {α : Type} (p : Prop) [Decidable p] {a b : SolanaM α}
    (ha : SwapCpiFree a) (hb : SwapCpiFree b) : SwapCpiFree (if p then a else b) := by
  by_cases hp : p
  · simpa only [hp, ↓reduceIte] using ha
  · simpa only [hp, ↓reduceIte] using hb
theorem scf_rawLoadU8 (p : Ptr) : SwapCpiFree (rawLoadU8 p) :=
  scf_of_eq (fun _ _ _ => rfl) (fun _ _ _ => rfl)
theorem scf_rawLoadU16 (p : Ptr) : SwapCpiFree (rawLoadU16 p) :=
  scf_of_eq (fun _ _ _ => rfl) (fun _ _ _ => rfl)
theorem scf_rawLoadU32 (p : Ptr) : SwapCpiFree (rawLoadU32 p) :=
  scf_of_eq (fun _ _ _ => rfl) (fun _ _ _ => rfl)
theorem scf_rawLoadU64 (p : Ptr) : SwapCpiFree (rawLoadU64 p) :=
  scf_of_eq (fun _ _ _ => rfl) (fun _ _ _ => rfl)
private theorem writeU64_swap (s : SvmState) (h2 : VerifyCpiHandler) (lp2 : List (List UInt8))
    (p v : UInt64) :
    (SvmState.writeU64 { s with cpiHandler := h2, linkedCalleeProgs := lp2 } p v) =
      { s.writeU64 p v with cpiHandler := h2, linkedCalleeProgs := lp2 } := rfl

theorem scf_rawStoreU8 (p : Ptr) (v : UInt8) : SwapCpiFree (rawStoreU8 p v) :=
  ⟨fun _ _ _ _ _ h => by
    cases h
    rfl⟩
theorem scf_rawStoreU32 (p : Ptr) (v : UInt32) : SwapCpiFree (rawStoreU32 p v) :=
  ⟨fun _ _ _ _ _ h => by
    cases h
    rfl⟩
theorem scf_rawStoreU64 (p : Ptr) (v : UInt64) : SwapCpiFree (rawStoreU64 p v) :=
  ⟨fun h2 lp2 s s' a h => by
    unfold rawStoreU64 at h ⊢
    cases h
    rw [writeU64_swap]⟩
theorem scf_rawStackAlloc (n : UInt64) : SwapCpiFree (rawStackAlloc n) :=
  ⟨fun _ _ _ _ _ h => by
    cases h
    rfl⟩
theorem scf_log64 (a b c d e : UInt64) : SwapCpiFree (log64 a b c d e) :=
  ⟨fun _ _ _ _ _ h => by
    cases h
    rfl⟩

theorem scf_sysGetClock (p : Ptr) : SwapCpiFree (sysGetClock p) := ⟨fun h2 lp2 s s' a h => by
  unfold sysGetClock at h ⊢
  by_cases h0 : (p == 0) = true
  · simp only [h0, ↓reduceIte] at h ⊢
    cases h
    rfl
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases h1 : (decide (p.toNat ≥ ACC_MEM_LO.toNat) || (p.toNat % 8 != 0)) = true
    · simp only [h1, ↓reduceIte] at h
      cases h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases h
      simp only [writeU64_swap]⟩

theorem scf_zeroWords (base off nWords : UInt64) : SwapCpiFree (zeroWords base off nWords) := by
  induction nWords using WellFounded.induction (r := fun x y : UInt64 => x.toNat < y.toNat)
      (InvImage.wf UInt64.toNat Nat.lt_wfRel.wf) generalizing off with
  | h n ih =>
    refine ⟨fun h2 lp2 s s' a hRun => ?_⟩
    rw [zeroWords] at hRun ⊢
    split at hRun
    · rename_i h0
      simp only [h0, ↓reduceDIte]
      exact (scf_pure ()).swap h2 lp2 s s' a hRun
    · rename_i hne
      simp only [hne]
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hLt : (n - 1).toNat < n.toNat := by
        have hNz : n.toNat ≠ 0 := fun hz => hne (by
          have : n = 0 := UInt64.toNat_inj.mp hz
          subst this
          rfl)
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
        omega
      exact (scf_bind (scf_rawStoreU64 _ _) (fun _ => ih (n - 1) hLt _)).swap h2 lp2 s s' a hRun

theorem scf_pubkeyEq (p1 p2 : Ptr) : SwapCpiFree (pubkeyEq p1 p2) := by
  unfold pubkeyEq
  exact scf_bind (scf_rawLoadU64 _) fun _ => scf_bind (scf_rawLoadU64 _) fun _ =>
    scf_ite _ (scf_pure _) (scf_bind (scf_rawLoadU64 _) fun _ => scf_bind (scf_rawLoadU64 _) fun _ =>
      scf_ite _ (scf_pure _) (scf_bind (scf_rawLoadU64 _) fun _ => scf_bind (scf_rawLoadU64 _) fun _ =>
        scf_ite _ (scf_pure _) (scf_bind (scf_rawLoadU64 _) fun _ => scf_bind (scf_rawLoadU64 _) fun _ =>
          scf_pure _)))

theorem scf_pubkeyCopy (dst src : Ptr) : SwapCpiFree (pubkeyCopy dst src) := by
  unfold pubkeyCopy
  exact scf_bind (scf_rawLoadU64 _) fun _ => scf_bind (scf_rawStoreU64 _ _) fun _ =>
    scf_bind (scf_rawLoadU64 _) fun _ => scf_bind (scf_rawStoreU64 _ _) fun _ =>
    scf_bind (scf_rawLoadU64 _) fun _ => scf_bind (scf_rawStoreU64 _ _) fun _ =>
    scf_bind (scf_rawLoadU64 _) fun _ => scf_rawStoreU64 _ _

theorem scf_checkedAdd64 (a b : UInt64) : SwapCpiFree (checkedAdd64 a b) := by
  unfold checkedAdd64
  exact scf_bind (scf_require _ _) fun _ => scf_pure _

private theorem bool_rec_split {P : Prop} {α : Type}
    (f : Bool.Reflects false P → α) (t : Bool.Reflects true P → α)
    (b : Bool) (hb : b.Reflects P) (Q : α → Prop)
    (hf : ∀ h, Q (f h)) (ht : ∀ h, Q (t h)) :
    Q (Bool.rec (motive := fun x => x.Reflects P → α) f t b hb) := by
  cases b
  · exact hf hb
  · exact ht hb

theorem scf_mulDiv64 (a b d : UInt64) : SwapCpiFree (mulDiv64 a b d) := by
  unfold mulDiv64 stackAlloc
  refine scf_bind (scf_require _ _) fun _ => scf_ite _ (scf_pure _) (scf_ite _ (scf_pure _)
    (scf_bind (scf_rawStackAlloc _) fun outBuf => scf_bind ?_ fun _ => scf_rawLoadU64 outBuf))
  conv =>
    arg 1
    whnf
  exact bool_rec_split (α := SolanaM Unit) _ _ _ _ SwapCpiFree
    (fun _ => scf_bind (scf_require _ _) fun _ => scf_rawStoreU64 _ _)
    (fun _ => scf_rawStoreU64 _ _)
theorem scf_getClockSlot : SwapCpiFree InsuranceModule.getClockSlot := by
  unfold InsuranceModule.getClockSlot stackAlloc loadU64
  exact scf_bind (scf_rawStackAlloc _) fun _ => scf_bind (scf_sysGetClock _) fun _ =>
    scf_bind (scf_require _ _) fun _ => scf_rawLoadU64 _
theorem scf_nextCursor (acc : AccountView) : SwapCpiFree (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  exact scf_bind (scf_rawLoadU8 _) fun _ =>
    scf_ite _ (scf_bind (scf_rawLoadU64 _) fun _ => scf_pure _) (scf_pure _)
theorem scf_skipAccounts (cursor rem : UInt64) : SwapCpiFree (skipAccounts cursor rem) := by
  induction rem using WellFounded.induction (r := fun x y : UInt64 => x.toNat < y.toNat)
      (InvImage.wf UInt64.toNat Nat.lt_wfRel.wf) generalizing cursor with
  | h n ih =>
    refine ⟨fun h2 lp2 s s' a hRun => ?_⟩
    rw [skipAccounts] at hRun ⊢
    split at hRun
    · rename_i h0
      simp only [h0, ↓reduceDIte]
      exact (scf_pure _).swap h2 lp2 s s' a hRun
    · rename_i hne
      simp only [hne, ↓reduceDIte]
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hLt : (n - 1).toNat < n.toNat := by
        have hNz : n.toNat ≠ 0 := fun hz => hne (UInt64.toNat_inj.mp hz)
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
        omega
      exact (scf_bind (scf_nextCursor _) (fun nxt => ih (n - 1) hLt nxt)).swap h2 lp2 s s' a hRun
theorem scf_parseIxOnly (input : Ptr) : SwapCpiFree (parseIxOnly input) := by
  unfold parseIxOnly numAccounts
  exact scf_bind (scf_rawLoadU64 _) fun _ => scf_bind (scf_skipAccounts _ _) fun _ =>
    scf_bind (scf_rawLoadU64 _) fun _ => scf_pure _
theorem scf_reqNonDup (acc : AccountView) (e : UInt64) : SwapCpiFree (AccountView.requireNonDup acc e) := by
  unfold AccountView.requireNonDup
  exact scf_bind (scf_rawLoadU8 _) fun _ => scf_require _ _
theorem scf_isWritable (a : AccountView) : SwapCpiFree (AccountView.isWritable a) := by
  unfold AccountView.isWritable
  exact scf_bind (scf_rawLoadU8 _) fun _ => scf_pure _
theorem scf_isSigner (a : AccountView) : SwapCpiFree (AccountView.isSigner a) := by
  unfold AccountView.isSigner
  exact scf_bind (scf_rawLoadU8 _) fun _ => scf_pure _
theorem scf_parseStrict2 (input dupErr : UInt64) : SwapCpiFree (parseStrict2 input dupErr) := by
  unfold parseStrict2 parse2 numAccounts
  exact scf_bind (scf_bind (scf_rawLoadU64 _) fun _ => scf_bind (scf_require _ _) fun _ =>
    scf_bind (scf_nextCursor _) fun _ => scf_bind (scf_nextCursor _) fun _ =>
    scf_bind (scf_skipAccounts _ _) fun _ => scf_bind (scf_rawLoadU64 _) fun _ => scf_pure _) fun _ =>
    scf_bind (scf_reqNonDup _ _) fun _ => scf_bind (scf_reqNonDup _ _) fun _ => scf_pure _
theorem scf_parseStrict4 (input dupErr : UInt64) : SwapCpiFree (parseStrict4 input dupErr) := by
  unfold parseStrict4 parse4 numAccounts
  exact scf_bind (scf_bind (scf_rawLoadU64 _) fun _ => scf_bind (scf_require _ _) fun _ =>
    scf_bind (scf_nextCursor _) fun _ => scf_bind (scf_nextCursor _) fun _ =>
    scf_bind (scf_nextCursor _) fun _ => scf_bind (scf_nextCursor _) fun _ =>
    scf_bind (scf_skipAccounts _ _) fun _ => scf_bind (scf_rawLoadU64 _) fun _ => scf_pure _) fun _ =>
    scf_bind (scf_reqNonDup _ _) fun _ => scf_bind (scf_reqNonDup _ _) fun _ =>
    scf_bind (scf_reqNonDup _ _) fun _ => scf_bind (scf_reqNonDup _ _) fun _ => scf_pure _
theorem scf_checkInsPool (pool : AccountView) (progId : Ptr) : SwapCpiFree (checkInsPool pool progId) := by
  unfold checkInsPool AccountView.dataLen loadU32
  exact scf_bind (scf_pubkeyEq _ _) fun _ => scf_bind (scf_require _ _) fun _ =>
    scf_bind (scf_rawLoadU64 _) fun _ => scf_bind (scf_require _ _) fun _ =>
    scf_bind (scf_rawLoadU32 _) fun _ => scf_require _ _
theorem scf_peekPoolKind (input : Ptr) : SwapCpiFree (peekPoolKind input) := by
  unfold peekPoolKind AccountView.dataLen loadU8
  exact scf_bind (scf_parseIxOnly _) fun _ => scf_bind (scf_rawLoadU64 _) fun _ =>
    scf_ite _ (scf_rawLoadU8 _) (scf_pure _)
theorem scf_requestNav (kind : UInt8) (mData : Ptr) : SwapCpiFree (requestNav kind mData) := by
  unfold requestNav loadU64
  exact scf_ite _ (scf_bind (scf_rawLoadU64 _) fun _ =>
    scf_bind (scf_rawLoadU64 _) fun _ => scf_checkedAdd64 _ _) (scf_rawLoadU64 _)

theorem scf_parseStrict7 (input dupErr : UInt64) : SwapCpiFree (parseStrict7 input dupErr) := by
  unfold parseStrict7 parse7 numAccounts
  exact scf_bind (scf_bind (scf_rawLoadU64 _) fun _ => scf_bind (scf_require _ _) fun _ =>
    scf_bind (scf_nextCursor _) fun _ => scf_bind (scf_nextCursor _) fun _ =>
    scf_bind (scf_nextCursor _) fun _ => scf_bind (scf_nextCursor _) fun _ =>
    scf_bind (scf_nextCursor _) fun _ => scf_bind (scf_nextCursor _) fun _ =>
    scf_bind (scf_nextCursor _) fun _ => scf_bind (scf_skipAccounts _ _) fun _ =>
    scf_bind (scf_rawLoadU64 _) fun _ => scf_pure _) fun _ =>
    scf_bind (scf_reqNonDup _ _) fun _ => scf_bind (scf_reqNonDup _ _) fun _ =>
    scf_bind (scf_reqNonDup _ _) fun _ => scf_bind (scf_reqNonDup _ _) fun _ =>
    scf_bind (scf_reqNonDup _ _) fun _ => scf_bind (scf_reqNonDup _ _) fun _ =>
    scf_bind (scf_reqNonDup _ _) fun _ => scf_pure _
theorem scf_checkSystemProg (sysProg : AccountView) : SwapCpiFree (checkSystemProg sysProg) := by
  unfold checkSystemProg loadU64
  exact scf_bind (scf_rawLoadU64 _) fun _ => scf_bind (scf_rawLoadU64 _) fun _ =>
    scf_bind (scf_rawLoadU64 _) fun _ => scf_bind (scf_rawLoadU64 _) fun _ => scf_require _ _
theorem scf_writeMeta (p : Ptr) (a : AccountView) (w sg : UInt8) : SwapCpiFree (writeMeta p a w sg) := by
  unfold writeMeta storeU64 storeU8
  exact scf_bind (scf_rawStoreU64 _ _) fun _ => scf_bind (scf_rawStoreU8 _ _) fun _ => scf_rawStoreU8 _ _
theorem scf_writeAccountInfo (p : Ptr) (a : AccountView) : SwapCpiFree (writeAccountInfo p a) := by
  unfold writeAccountInfo storeU64 storeU8
  exact scf_bind (scf_rawLoadU64 _) fun _ => scf_bind (scf_rawLoadU8 _) fun _ =>
    scf_bind (scf_rawLoadU8 _) fun _ => scf_bind (scf_rawLoadU8 _) fun _ =>
    scf_bind (scf_rawStoreU64 _ _) fun _ => scf_bind (scf_rawStoreU64 _ _) fun _ =>
    scf_bind (scf_rawStoreU64 _ _) fun _ => scf_bind (scf_rawStoreU64 _ _) fun _ =>
    scf_bind (scf_rawStoreU64 _ _) fun _ => scf_bind (scf_rawStoreU64 _ _) fun _ =>
    scf_bind (scf_rawStoreU8 _ _) fun _ => scf_bind (scf_rawStoreU8 _ _) fun _ => scf_rawStoreU8 _ _
theorem scf_writeInstruction (p pk m n d l : Ptr) : SwapCpiFree (writeInstruction p pk m n d l) := by
  unfold writeInstruction storeU64
  exact scf_bind (scf_rawStoreU64 _ _) fun _ => scf_bind (scf_rawStoreU64 _ _) fun _ =>
    scf_bind (scf_rawStoreU64 _ _) fun _ => scf_bind (scf_rawStoreU64 _ _) fun _ => scf_rawStoreU64 _ _
theorem scf_writeInsPoolPdaSeedsD (sbuf mk cd dl : Ptr) (bump : UInt8) (tag : UInt64) :
    SwapCpiFree (writeInsPoolPdaSeedsD sbuf mk cd dl bump tag) := by
  unfold writeInsPoolPdaSeedsD writeInsPoolPdaSeeds writeInsPoolPdaSeeds5 loadU64 storeU64 storeU8
  refine scf_bind (scf_rawLoadU64 _) fun _ => scf_ite _
    (scf_bind (scf_bind (scf_rawStoreU64 _ _) fun _ => scf_bind (scf_rawStoreU8 _ _) fun _ =>
      scf_bind (scf_rawStoreU64 _ _) fun _ => scf_bind (scf_rawStoreU64 _ _) fun _ =>
      scf_bind (scf_rawStoreU64 _ _) fun _ => scf_bind (scf_rawStoreU64 _ _) fun _ =>
      scf_bind (scf_rawStoreU64 _ _) fun _ => scf_bind (scf_rawStoreU64 _ _) fun _ =>
      scf_bind (scf_rawStoreU64 _ _) fun _ => scf_bind (scf_rawStoreU64 _ _) fun _ =>
      scf_bind (scf_rawStoreU64 _ _) fun _ => scf_bind (scf_rawStoreU64 _ _) fun _ => scf_pure _)
      fun _ => scf_pure _)
    (scf_bind (scf_rawStoreU64 _ _) fun _ => scf_bind (scf_rawStoreU8 _ _) fun _ =>
      scf_bind (scf_rawStoreU64 _ _) fun _ => scf_bind (scf_rawStoreU64 _ _) fun _ =>
      scf_bind (scf_rawStoreU64 _ _) fun _ => scf_bind (scf_rawStoreU64 _ _) fun _ =>
      scf_bind (scf_rawStoreU64 _ _) fun _ => scf_bind (scf_rawStoreU64 _ _) fun _ =>
      scf_bind (scf_rawStoreU64 _ _) fun _ => scf_bind (scf_rawStoreU64 _ _) fun _ =>
      scf_bind (scf_rawStoreU64 _ _) fun _ => scf_bind (scf_rawStoreU64 _ _) fun _ =>
      scf_bind (scf_rawStoreU64 _ _) fun _ => scf_rawStoreU64 _ _)

#print axioms scf_mulDiv64
#print axioms scf_parseStrict7
#print axioms scf_writeInsPoolPdaSeedsD
end Percolator.Verify.TypedInsNoDilutionSwap
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsNoDilutionSwap."
