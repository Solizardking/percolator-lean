import Percolator.PercolatorVault
import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Verify.Hygiene

/-!
`linkedCalleeProgs` across `cpiVaultTransfer7` with trailing accounts (Issue #176).

`LinkKeep m`: a successful run of `m` keeps `linkedCalleeProgs`. It holds for every primitive, including
`sysInvokeSignedC`, hence for the whole `cpiVaultTransfer7` with its trailing-account loop
(`lk_transfer7`). `syscall_linked` combines the two: the state at the linked syscall of a successful
`cpiVaultTransfer7` run has the `linkedCalleeProgs` of the state the helper started from. The backward wire
lemma `AbstractShareLedgerVaultWithdraw.withdraw_cpi_wire_trail` does not export this field.
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdrawTrailCfg

open LeanSVM LeanSVM.Verify LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator Percolator.PercolatorVault

/-- A successful run keeps `linkedCalleeProgs`. -/
def LinkKeep {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a t, m s = .ok a t → t.linkedCalleeProgs = s.linkedCalleeProgs

theorem lk_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} (hm : LinkKeep m)
    (hf : ∀ a, LinkKeep (f a)) : LinkKeep (m >>= f) := fun s b t h => by
  obtain ⟨a, mid, h1, h2⟩ := (bind_ok_iff ..).mp h
  exact (hf a mid b t h2).trans (hm s a mid h1)

theorem lk_ite {α : Type} (p : Prop) [Decidable p] {a b : SolanaM α} (ha : LinkKeep a) (hb : LinkKeep b) :
    LinkKeep (if p then a else b) := by
  by_cases hp : p
  · simpa only [hp, ↓reduceIte] using ha
  · simpa only [hp, ↓reduceIte] using hb

theorem lk_pure {α : Type} (a : α) : LinkKeep (pure a : SolanaM α) := fun _ _ _ h => by
  cases h
  rfl

theorem lk_require (c : Bool) (e : UInt64) : LinkKeep (SolanaM.require c e) := fun _ _ _ h => by
  unfold SolanaM.require at h
  cases c
  · cases h
  · cases h
    rfl

theorem lk_rawLoadU8 (p : Ptr) : LinkKeep (rawLoadU8 p) := fun _ _ _ h => by
  cases h
  rfl

theorem lk_rawLoadU64 (p : Ptr) : LinkKeep (rawLoadU64 p) := fun _ _ _ h => by
  cases h
  rfl

theorem lk_loadU8 (p off : Ptr) : LinkKeep (loadU8 p off) := lk_rawLoadU8 (p + off)

theorem lk_loadU64 (p off : Ptr) : LinkKeep (loadU64 p off) := lk_rawLoadU64 (p + off)

theorem lk_storeU8 (p off : Ptr) (v : UInt8) : LinkKeep (storeU8 p off v) := fun _ _ _ h => by
  unfold storeU8 rawStoreU8 at h
  cases h
  rfl

theorem lk_storeU32 (p off : Ptr) (v : UInt32) : LinkKeep (storeU32 p off v) := fun _ _ _ h => by
  unfold storeU32 rawStoreU32 at h
  cases h
  rfl

theorem lk_storeU64 (p off : Ptr) (v : UInt64) : LinkKeep (storeU64 p off v) := fun _ _ _ h => by
  unfold storeU64 rawStoreU64 at h
  cases h
  rfl

theorem lk_stackAlloc (n : UInt64) : LinkKeep (stackAlloc n) := fun _ _ _ h => by
  unfold stackAlloc rawStackAlloc at h
  cases h
  rfl

theorem lk_sys (ix infos n seeds ns : UInt64) : LinkKeep (sysInvokeSignedC ix infos n seeds ns) := by
  intro s rc t h
  unfold sysInvokeSignedC at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h
       rfl)
    | cases h

/-- One structural step of a `LinkKeep` derivation. -/
macro "lk_step" : tactic => `(tactic| with_reducible first
  | exact lk_pure _ | exact lk_require _ _ | exact lk_rawLoadU8 _ | exact lk_loadU8 _ _
  | exact lk_rawLoadU64 _ | exact lk_loadU64 _ _ | exact lk_storeU8 .. | exact lk_storeU32 ..
  | exact lk_storeU64 .. | exact lk_stackAlloc _ | exact lk_sys .. | assumption
  | refine lk_bind ?_ (fun _ => ?_) | refine lk_ite _ ?_ ?_)

theorem lk_writeMeta (p : Ptr) (a : AccountView) (w sg : UInt8) : LinkKeep (writeMeta p a w sg) := by
  unfold writeMeta
  repeat' lk_step

theorem lk_writeInfo (p : Ptr) (a : AccountView) : LinkKeep (writeAccountInfo p a) := by
  unfold writeAccountInfo AccountView.dataLen
  repeat' lk_step

theorem lk_nextCursor (a : AccountView) : LinkKeep (AccountView.nextCursor a) := by
  unfold AccountView.nextCursor
  repeat' lk_step

theorem lk_trailLoop (metas infos nTrail : UInt64) : ∀ (k : Nat) (cur : AccountView) (i : UInt64),
    16 - i.toNat = k → LinkKeep (appendTrailReadonlyLoop cur metas infos i nTrail)
  | k, cur, i, hk => by
    rw [appendTrailReadonlyLoop]
    by_cases h : i < 16
    · simp only [h, ↓reduceDIte]
      have hlt : i.toNat < 16 := UInt64.lt_iff_toNat_lt.mp h
      have hadd : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      have ih (nxt : AccountView) := lk_trailLoop metas infos nTrail (k - 1) nxt (i + 1) (by omega)
      have h1 := lk_writeMeta
      have h2 := lk_writeInfo
      have h3 := lk_nextCursor
      unfold PercolatorVault.requireNonDup
      repeat' lk_step
      all_goals with_reducible first
        | exact h1 _ _ _ _
        | exact h2 _ _
        | exact h3 _
        | exact ih _
    · simp only [h, ↓reduceDIte]
      exact lk_pure _
termination_by k => k
decreasing_by omega

theorem lk_transfer7 (percProg : AccountView) (accs7 : Ptr) (op : UInt8) (amount : UInt64) (vk : Ptr)
    (bump usePda : UInt8) (trailStart : AccountView) (nTrail : UInt64) :
    LinkKeep (cpiVaultTransfer7 percProg accs7 op amount vk bump usePda trailStart nTrail) := by
  unfold cpiVaultTransfer7 writeInstruction writePvPdaSeeds
  have h1 := lk_writeMeta
  have h2 := lk_writeInfo
  have h3 (cur : AccountView) (m i : UInt64) := lk_trailLoop m i nTrail _ cur 0 rfl
  repeat' lk_step
  all_goals with_reducible first
    | exact h1 _ _ _ _
    | exact h2 _ _
    | exact h3 _ _ _

/-- The syscall state of a successful `cpiVaultTransfer7` run keeps the starting `linkedCalleeProgs`. -/
theorem syscall_linked {percProg : AccountView} {accs7 : Ptr} {op : UInt8} {amount : UInt64} {vk : Ptr}
    {bump usePda : UInt8} {trailStart : AccountView} {nTrail : UInt64} {s u t : SvmState} {call : CpiCallArgs}
    (run : cpiVaultTransfer7 percProg accs7 op amount vk bump usePda trailStart nTrail s = .ok () t)
    (step : sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen u = .ok 0 t) :
    u.linkedCalleeProgs = s.linkedCalleeProgs :=
  (lk_sys _ _ _ _ _ u 0 t step).symm.trans (lk_transfer7 _ _ _ _ _ _ _ _ _ s () t run)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdrawTrailCfg."
end Percolator.Verify.AbstractVaultLinkedWithdrawTrailCfg
