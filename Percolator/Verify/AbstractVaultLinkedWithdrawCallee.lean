import Percolator.Verify.AbstractVaultLinkedWithdrawCalleeAux
import LeanSVM.Verify.Hygiene

/-!
Linked-CPI callee replay for Core Op 7 `WithdrawCollateral` under the clock-carrying callee (Issue #176).

`cr_withdrawCollateral` is `ClockReplaySafe` of the whole compiled `handleWithdrawCollateral`, for any number
of trailing market accounts: `parseStrict7Trail`, the clock read, the per-leg freshness loop with its market
lookups and margin arithmetic, and the PDA-signed SPL transfer. `replay_core_withdrawCollateral` replays a
run on the marshaled callee state with the caller's sysvars installed (`withChainClock`) to the top-level
`serializeTx` state of the pre-CPI commit with identical post-memory, and `dispatch_withdrawCollateral`
selects the handler from `Core.dispatch` on the opcode byte.
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdrawCallee

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.VaultOps Percolator.Core.Kernels
open Percolator.Verify.AbstractAuthenticCoreReplayPrims Percolator.Verify.AbstractLinkedCoreClock
open Percolator.Verify.AbstractVaultLinkedWithdrawCalleeAux

theorem cr_legFreshMkt (pfl lp mkt pid slot : UInt64) (rl : Bool) :
    ClockReplaySafe (verifyLegFreshAgainstMkt pfl lp mkt pid slot rl) := by
  unfold verifyLegFreshAgainstMkt effQtyCeil mulDiv64CeilSat AccountView.dataLen
  have h1 := cr_mulDivCeil
  have h2 := cr_checkedAdd
  have h3 := cr_marginAdl
  have h4 := cr_reqKeyEq
  have h5 := cr_mulDiv
  cr_go
  all_goals with_reducible first
    | exact h1 _ _ _
    | exact h2 _ _
    | exact h3 _ _ _ _ _ _
    | exact h4 _ _ _
    | exact h5 _ _ _
    | trace_state

theorem cr_findArr (arr key : UInt64) : ∀ (k : Nat) (i count : UInt64), count.toNat - i.toNat = k →
    ClockReplaySafe (findMktInArrLoop arr key i count)
  | k, i, count, hk => by
    rw [findMktInArrLoop]
    by_cases h : i < count
    · simp only [h, ↓reduceDIte]
      have hlt : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp h
      have hadd : (i + 1).toNat = i.toNat + 1 := by
        have := count.toNat_lt
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      have ih := cr_findArr arr key (k - 1) (i + 1) count (by omega)
      cr_go
    · simp only [h, ↓reduceDIte]
      exact cr_pure _
termination_by k => k
decreasing_by omega

theorem cr_findTrail (key : UInt64) : ∀ (k : Nat) (cur rem : UInt64), rem.toNat = k →
    ClockReplaySafe (findMktInTrailLoop cur key rem)
  | k, cur, rem, hk => by
    rw [findMktInTrailLoop]
    by_cases h : rem > 0
    · simp only [h, ↓reduceDIte]
      have hpos : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp h
      have hsub : (rem - 1).toNat = rem.toNat - 1 := u64_sub_toNat_noWrap (by
        change 1 ≤ rem.toNat
        omega)
      have ih (nxt : UInt64) := cr_findTrail key (k - 1) nxt (rem - 1) (by omega)
      have h1 := cr_nextCursor
      cr_go
      all_goals with_reducible first
        | exact h1 _
        | exact ih _
        | trace_state
    · simp only [h, ↓reduceDIte]
      exact cr_pure _
termination_by k => k
decreasing_by omega

theorem cr_legMktFresh (pfl lp ctx slot : UInt64) (rl : Bool) :
    ClockReplaySafe (verifyLegMktFresh pfl lp ctx slot rl) := by
  unfold verifyLegMktFresh
  have h1 (arr key i count : UInt64) := cr_findArr arr key _ i count rfl
  have h2 (key cur rem : UInt64) := cr_findTrail key _ cur rem rfl
  have h3 := cr_legFreshMkt
  cr_go
  all_goals with_reducible first
    | exact h1 _ _ _ _
    | exact h2 _ _ _
    | exact h3 _ _ _ _ _ _
    | trace_state

theorem cr_legsFresh (pfl ctx slot : UInt64) (rl : Bool) : ∀ (k : Nat) (idx : UInt64),
    (MAX_LEGS - idx).toNat = k → ClockReplaySafe (checkAllLegsFreshLoop pfl ctx slot idx rl)
  | k, idx, hk => by
    rw [checkAllLegsFreshLoop]
    by_cases h : idx >= MAX_LEGS
    · simp only [h, ↓reduceDIte]
      exact cr_pure _
    · simp only [h, ↓reduceDIte]
      have hlt : idx.toNat < MAX_LEGS.toNat :=
        Nat.lt_of_not_ge fun hge => h (UInt64.le_iff_toNat_le.mpr hge)
      have hmax : MAX_LEGS.toNat = 8 := rfl
      have hadd : (idx + 1).toNat = idx.toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      have e1 : (MAX_LEGS - idx).toNat = MAX_LEGS.toNat - idx.toNat := u64_sub_toNat_noWrap (by omega)
      have e2 : (MAX_LEGS - (idx + 1)).toNat = MAX_LEGS.toNat - (idx + 1).toNat :=
        u64_sub_toNat_noWrap (by omega)
      have ih := cr_legsFresh pfl ctx slot rl (k - 1) (idx + 1) (by omega)
      have h1 := cr_legMktFresh
      cr_go
      all_goals with_reducible first
        | exact h1 _ _ _ _ _
        | trace_state
termination_by k => k
decreasing_by omega

theorem cr_withdrawCollateral : ClockReplaySafe (handleWithdrawCollateral ACC_MEM_LO) := by
  unfold handleWithdrawCollateral Dex.sub_totalCapital Dex.sub_vaultBalance
  have h1 := cr_parse7Trail
  have h2 := cr_reqSigner
  have h3 := cr_reqWritable
  have h4 := cr_ownedMagic
  have h5 := cr_reqKeyEq
  have h6 := cr_reqKeyNe
  have h7 := cr_checkVaultMint
  have h8 (pfl ctx slot : UInt64) := cr_legsFresh pfl ctx slot true _ 0 rfl
  have h9 := cr_checkedSub
  have h10 := cr_checkedAdd
  have h11 := cr_subAt
  have h12 := cr_xferSigned
  cr_go
  all_goals with_reducible first
    | exact h1 _ _
    | exact h2 _
    | exact h3 _
    | exact h4 _ _ _ _ _
    | exact h5 _ _ _
    | exact h6 _ _ _
    | exact h7 _ _ _ _
    | exact h8 _ _ _
    | exact h9 _ _ _
    | exact h10 _ _
    | exact h11 _ _ _ _
    | exact h12 _ _ _ _ _ _ _ _ _ _
    | trace_state

/-- Replay the compiled Core `handleWithdrawCollateral` from the marshaled CPI callee state `cs` carrying the
    caller's sysvars to the top-level `serializeTx` state of the pre-CPI commit, with identical post-memory. -/
theorem replay_core_withdrawCollateral {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {sMid cs cs' : SvmState} {cpiMetas : List TxAccMeta} {cpiSg : List Pubkey} {cpiIx : ByteArray}
    {coreId : Pubkey}
    (hEq : CoreVaultStateEq cs (serializeTx (commitTx c metas sg sMid) cpiMetas cpiSg cpiIx coreId))
    (hRun : handleWithdrawCollateral ACC_MEM_LO (withChainClock c cs) = .ok () cs') :
    ∃ t, handleWithdrawCollateral ACC_MEM_LO
        (serializeTx (commitTx c metas sg sMid) cpiMetas cpiSg cpiIx coreId) = .ok () t ∧ t.mem = cs'.mem :=
  let ⟨t, h, hM⟩ := clock_replay cr_withdrawCollateral hEq hRun
  ⟨t, h, hM.symm⟩

/-- Installing the chain sysvars keeps a serialized input valid (memory is unchanged). -/
theorem validInput_withChainClock {c : Chain} {cs : SvmState} {specs : List SerializedAccSpec} {n : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs n) :
    ValidSerializedInput (withChainClock c cs) ACC_MEM_LO specs n :=
  ⟨hv.aboveAccLo, hv.noWrap, hv.lenLt64, hv.numAccsEq, hv.slotsValid, hv.ixLenEq⟩

/-- On a valid 9-byte-instruction input whose opcode byte is `WithdrawCollateral`, `Core.dispatch` is
    `handleWithdrawCollateral`. With `validInput_withChainClock` this covers `coreDispatchClock c` on a
    marshaled callee state, which is `Core.dispatch` on `withChainClock c cs` by definition. -/
theorem dispatch_withdrawCollateral {s s' : SvmState} {specs : List SerializedAccSpec}
    (hv : ValidSerializedInput s ACC_MEM_LO specs 9)
    (hOp : s.mem (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.withdrawCollateral)
    (hDisp : Core.dispatch ACC_MEM_LO s = .ok () s') :
    handleWithdrawCollateral ACC_MEM_LO s = .ok () s' := by
  unfold Core.dispatch at hDisp
  obtain ⟨⟨n, first, ixS, pid⟩, s1, hP, hRest⟩ := (bind_ok_iff ..).mp hDisp
  rw [hv.parseIxOnly_valid] at hP
  cases hP
  obtain ⟨_, s2, hReq, hRest2⟩ := (bind_ok_iff ..).mp hRest
  cases hReq
  obtain ⟨op, s3, hLd, hRest3⟩ := (bind_ok_iff ..).mp hRest2
  unfold loadU8 rawLoadU8 SvmState.readU8 at hLd
  rw [u64_add_0] at hLd
  cases hLd
  rw [hOp] at hRest3
  exact by simpa [IxOp.withdrawCollateral, IxOp.depositCollateral, IxOp.initDex, IxOp.createMarket,
    IxOp.updateOracle, IxOp.initPortfolio] using hRest3

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdrawCallee."
end Percolator.Verify.AbstractVaultLinkedWithdrawCallee
