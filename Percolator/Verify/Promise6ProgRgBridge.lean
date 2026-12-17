/-
  Percolator.Verify.Promise6ProgRgBridge
  Bridge from a compiled owner-scoped write footprint (`HandlerFoot`, `PromiseCompanionFootprintsA`) to the Agave
  external-step relation `AgaveExternalIxStep` (#176).
  PROVED here, with no CPI policy hypothesis:
  * `foot_external`: for a program `m` with a `HandlerFoot room m` whose stack room satisfies the HYPOTHESIS
    `room ≤ STACK_MEM_HI.toNat` (both matcher instances below discharge it by `decide`), and whose id is neither
    the System program (`Pubkey.zero`) nor SPL Token v1, EVERY transaction `executeChainTxnWithCpi c progId m ..`
    under `AgaveTxBounds` (successful or reverted, any CPI handler) is an `AgaveExternalIxStep progId`: accounts of
    other owners are equal before and after, and an account that ends up owned by another program was already that
    account or is empty.
  * `limitMatcher_external` / `oracleAmm_external`: the two instances for the compiled `LimitMatcher.dispatch`
    (6 opcodes) and `OracleAmmMatcher.dispatch` (4 opcodes).
  NOT proved here: anything about the five CPI-bearing companions (`InsuranceModule`, `PercolatorVault`,
  `IncentivesModule`, `GovernanceModule`, `RewardModule`). They have no `HandlerFoot` (their CPIs write accounts of
  other owners), and they are not `AgaveExternalIxStep`s of their own id when they move SPL tokens.
-/
import Percolator.Verify.PromiseCompanionFootprintsB
import Percolator.Verify.PromiseCompanionFootprintsC

namespace Percolator.Verify.Promise6ProgRgBridge

open LeanSVM LeanSVM.Verify
open Percolator.Verify.PromiseCompanionFootprintsA

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
  {hCpi : VerifyCpiHandler} {sPost : SvmState} {room : Nat} {m : Ptr → SolanaM Unit}

/-- **Memory wall of a footprint**: after a successful run, a byte of account memory changed only if it is a data
    byte (within the serialized length) of a real non-duplicate slot whose account is owned by `progId`. -/
theorem foot_mem (foot : HandlerFoot room m) (hroom : room ≤ STACK_MEM_HI.toNat)
    (hB : AgaveTxBounds c metas signers ix)
    (run : m ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) {x : UInt64}
    (hx : ACC_MEM_LO.toNat ≤ x.toNat)
    (out : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(Nat.lt_of_lt_of_eq hj
        (txAccSpecs_length c metas signers).symm)).isDup = false →
      (c.acctOrEmpty (metas[j]'hj).key).owner = progId →
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 88)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x) :
    sPost.mem x = (serializeTx c metas signers ix progId).mem x := by
  have fr := foot (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB) hroom run
  refine fr.mem x ?_
  rintro (lt | ⟨j, hj, nd, own, hin⟩)
  · exact absurd lt (Nat.not_lt.mpr (Nat.le_trans (show STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat by decide) hx))
  · have hj' : j < metas.length := by rwa [txAccSpecs_length] at hj
    obtain ⟨-, hi, -, -, ow, -, len, -⟩ := serializeTx_slot_info c metas signers ix progId hB hj' nd
    have dp := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
    rw [serializeTxWithCpi_readPubkey, serializeTxWithCpi_readPubkey, ow,
      serializeTx_progId_eq c metas signers ix progId hB] at own
    refine out j hj' nd own ?_
    have sz : (UInt64.ofNat (c.acctOrEmpty (metas[j]'hj').key).data.size).toNat ≤
        (c.acctOrEmpty (metas[j]'hj').key).data.size := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_le _ _
    rw [serializeTxWithCpi_readU64, len, UInt64.toNat_sub, dp] at hin
    have := x.toNat_lt
    simp only [inSpanNat, UInt64.toNat_add, UInt64.toNat_ofNat]
    omega

/-- The header of every real non-duplicate slot (duplicate marker, flags, key, owner, lamports, data length: the
    first 88 bytes) is unchanged by a successful run. -/
theorem foot_header (foot : HandlerFoot room m) (hroom : room ≤ STACK_MEM_HI.toNat)
    (hB : AgaveTxBounds c metas signers ix)
    (run : m ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) {j : Nat}
    (hj : j < metas.length)
    (nd : ((txAccSpecs c metas signers)[j]'(Nat.lt_of_lt_of_eq hj
      (txAccSpecs_length c metas signers).symm)).isDup = false) {x : UInt64}
    (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 88 x) :
    sPost.mem x = (serializeTx c metas signers ix progId).mem x := by
  obtain ⟨lo, hi, -⟩ := serializeTx_slot_info c metas signers ix progId hB hj nd
  unfold inSpanNat at hx
  refine foot_mem foot hroom hB run (by omega) fun i hi' ndi _ hin => ?_
  by_cases e : i = j
  · subst e
    simp only [inSpanNat, UInt64.toNat_add, UInt64.toNat_ofNat] at hin
    omega
  · obtain ⟨-, hii, -⟩ := serializeTx_slot_info c metas signers ix progId hB hi' ndi
    refine inSlotFull_disjoint_of_ne c metas signers ix progId hB hi' hj e ndi nd (x := x) (by
      unfold inSlotFull inSpanNat
      omega) ?_
    simp only [inSpanNat, UInt64.toNat_add, UInt64.toNat_ofNat] at hin
    unfold inSlotFull inSpanNat
    omega

/-- **Backtrack**: an account that a successful transaction leaves owned by ANOTHER program was the same account
    before, or did not exist before and is empty. -/
theorem foot_backtrack (foot : HandlerFoot room m) (hroom : room ≤ STACK_MEM_HI.toNat)
    (hSys : progId ≠ Pubkey.zero) (hB : AgaveTxBounds c metas signers ix)
    (run : m ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) {k : Pubkey}
    {a' : ChainAcct} (post : (commitTx c metas signers sPost).accts k = some a') (own : a'.owner ≠ progId) :
    c.accts k = some a' ∨ (c.accts k = none ∧ a'.data.size = 0) := by
  cases pre : c.accts k with
  | none =>
    refine Or.inr ⟨rfl, (commitTx_noNoneToLive_of_not_dirtyKey c metas signers ix progId sPost
      (fun k => (c.acctOrEmpty k).owner = progId) hB (fun x hx hnd => ?_) ?_ pre post).1⟩
    · refine foot_mem foot hroom hB run hx fun j hj nd ow hin => hnd j hj nd ow ?_
      obtain ⟨-, hi, -⟩ := serializeTx_slot_info c metas signers ix progId hB hj nd
      simp only [inSpanNat, UInt64.toNat_add, UInt64.toNat_ofNat] at hin
      unfold inSlotFull inSpanNat
      omega
    · simp only [Chain.acctOrEmpty, pre]
      exact fun h => hSys h.symm
  | some a =>
    by_cases ow : a.owner = progId
    · exfalso
      cases hw : metaIsWritable metas k with
      | false =>
        rw [commitTx_readOnly_eq c metas signers sPost hw, pre] at post
        cases post
        exact own ow
      | true =>
        obtain ⟨j, hj, hkj, nd, -⟩ := commitTx_writable_slot c metas signers sPost hw
        obtain ⟨-, hi, -⟩ := serializeTx_slot_info c metas signers ix progId hB hj nd
        refine (commitTx_writable_slot_read c metas signers ix progId sPost k a hB pre j hj hkj nd hw ?_ ?_).elim
          fun _ rd => ?_
        rotate_left 2
        · obtain ⟨hb, bo, -⟩ := rd
          rw [post] at hb
          cases hb
          exact own (bo.trans ow)
        all_goals
          intro x hx
          refine foot_header foot hroom hB run hj nd ?_
          simp only [inSpanNat, UInt64.toNat_add, UInt64.toNat_ofNat] at hx ⊢
          omega
    · exact Or.inl ((foot.kept hroom hB run k a pre ow).symm.trans post ▸ rfl)

/-- **External-step bridge**: every transaction of a footprinted program that is neither the System program nor
    SPL Token v1 is an `AgaveExternalIxStep` of its own program id (reverted transactions leave the chain as is).
    `hroom : room ≤ STACK_MEM_HI.toNat` is the minimum stack-space requirement of `HandlerFoot`: a run needs
    `room ≤ s.stackSp.toNat ≤ STACK_MEM_HI.toNat`, so the footprint's stack writes stay below `s.stackSp` and
    therefore out of account memory. Both matcher instances discharge it. -/
theorem foot_external (foot : HandlerFoot room m) (hroom : room ≤ STACK_MEM_HI.toNat)
    (hSys : progId ≠ Pubkey.zero) (hSpl : progId ≠ splTokenProgId) (hB : AgaveTxBounds c metas signers ix)
    (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop) :
    AgaveExternalIxStep progId isOffCurve isProgPda allowedSigners c
      (executeChainTxnWithCpi c progId m metas signers ix hCpi) := by
  refine executeChainTxnWithCpi_preserves (Inv := AgaveExternalIxStep progId isOffCurve isProgPda allowedSigners c)
    ⟨Nat.le_refl _, fun _ a h _ => ⟨a.lamports, Nat.le_refl _, h⟩, ?_, fun h => absurd h hSpl⟩
    fun sPost run => ⟨Nat.le_refl _, fun k a h ow => ⟨a.lamports, Nat.le_refl _, foot.kept hroom hB run k a h ow⟩,
      ?_, fun h => absurd h hSpl⟩
  · rintro _ _ a' - (h | ⟨_, h, ow⟩) post rfl
    · exact absurd (h.symm.trans post).symm (Option.some_ne_none a')
    · exact absurd (congrArg ChainAcct.owner (Option.some.inj (h.symm.trans post))) ow
  · rintro _ _ a' ne pre post rfl _ hi
    rcases foot_backtrack foot hroom hSys hB run post ne with same | ⟨-, sz⟩
    · rcases pre with h | ⟨_, h, ow⟩
      · exact absurd (h.symm.trans same).symm (Option.some_ne_none a')
      · exact absurd (congrArg ChainAcct.owner (Option.some.inj (h.symm.trans same))) ow
    · exact absurd hi (by omega)

/-- **`LimitMatcher` is an external step**: any transaction of the compiled `LimitMatcher.dispatch`. -/
theorem limitMatcher_external (hSys : progId ≠ Pubkey.zero) (hSpl : progId ≠ splTokenProgId)
    (hB : AgaveTxBounds c metas signers ix) (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop) :
    AgaveExternalIxStep progId isOffCurve isProgPda allowedSigners c
      (executeChainTxnWithCpi c progId LimitMatcher.dispatch metas signers ix hCpi) :=
  foot_external PromiseCompanionFootprintsB.limitMatcher_dispatch_foot (by decide) hSys hSpl hB _ _ _
/-- **`OracleAmmMatcher` is an external step**: any transaction of the compiled `OracleAmmMatcher.dispatch`. -/
theorem oracleAmm_external (hSys : progId ≠ Pubkey.zero) (hSpl : progId ≠ splTokenProgId)
    (hB : AgaveTxBounds c metas signers ix) (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop) :
    AgaveExternalIxStep progId isOffCurve isProgPda allowedSigners c
      (executeChainTxnWithCpi c progId OracleAmmMatcher.dispatch metas signers ix hCpi) :=
  foot_external PromiseCompanionFootprintsC.oracleAmm_dispatch_foot (by decide) hSys hSpl hB _ _ _

end Percolator.Verify.Promise6ProgRgBridge
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.Promise6ProgRgBridge."
