import Percolator.Verify.AbstractLinkedCoreClock
import LeanSVM.Verify.Hygiene

/-!
Clock-carrying replay of the compiled Core `UpdateOracle` handler (Issue #176).

`cr_handleUpdateOracle` shows that `Core.SimpleOps.handleUpdateOracle`, which reads the Clock sysvar, is
`ClockReplaySafe`: a run on the marshaled CPI callee state with the caller's sysvars installed replays on the
top-level `serializeTx` state. `dispatch_updateOracle` identifies `Core.dispatch` with the handler on a valid
18-byte-instruction input whose opcode byte is `UpdateOracle`.
-/
namespace Percolator.Verify.AbstractOracleLinkedCoreOp

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.SimpleOps
open Percolator.Verify.AbstractAuthenticCoreReplayPrims Percolator.Verify.AbstractLinkedCoreClock

theorem cr_fail {α : Type} (e : UInt64) : ClockReplaySafe (SolanaM.fail e : SolanaM α) :=
  ⟨fun _ _ _ _ _ hRun => by cases hRun⟩

theorem cr_rawStoreU64 (p : Ptr) (v : UInt64) : ClockReplaySafe (rawStoreU64 p v) := by
  have h := cr_storeU64 p 0 v
  unfold storeU64 at h
  rwa [u64_add_0] at h

theorem cr_skipAccs_aux : ∀ k (cur : AccountView) (n : UInt64), n.toNat = k →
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
    unfold AccountView.nextCursor
    exact cr_bind (cr_bind (cr_rawLoadU8 _) fun d => cr_ite ((d == ABI.nonDupMarker) = true)
        (cr_bind (cr_rawLoadU64 _) fun _ => cr_pure _) (cr_pure _)) fun nxt =>
      cr_skipAccs_aux k nxt (n - 1) (by
        have h1Nat : (1 : UInt64).toNat = 1 := rfl
        have h1 : (1 : UInt64).toNat ≤ n.toNat := by omega
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)]
        omega)

theorem cr_skipAccs (cur : AccountView) (n : UInt64) : ClockReplaySafe (Input.skipAccounts cur n) :=
  cr_skipAccs_aux n.toNat cur n rfl

/-- Syntax-directed `ClockReplaySafe` proof search over binds, conditionals and the primitive actions. -/
macro "cr_auto" : tactic => `(tactic| repeat' with_reducible first
  | exact cr_pure _ | exact cr_require _ _ | exact cr_fail _ | exact cr_getClockSlot
  | exact cr_rawLoadU8 _ | exact cr_rawLoadU32 _ | exact cr_rawLoadU64 _
  | exact cr_loadU8 _ _ | exact cr_loadU32 _ _ | exact cr_loadU64 _ _
  | exact cr_storeU8 _ _ _ | exact cr_storeU32 _ _ _ | exact cr_storeU64 _ _ _ | exact cr_rawStoreU64 _ _
  | exact cr_stackAlloc _ | exact cr_pubkeyEq _ _ | exact cr_skipAccs _ _
  | refine cr_bind ?_ (fun _ => ?_) | refine cr_ite _ ?_ ?_ | split)

theorem cr_mulDiv64 (a b d : UInt64) : ClockReplaySafe (Math.mulDiv64 a b d) := by
  unfold Math.mulDiv64
  cr_auto
  show ClockReplaySafe (ite _ (rawStoreU64 _ _) (SolanaM.require _ _ >>= fun _ => rawStoreU64 _ _))
  cr_auto

theorem cr_mulDiv64Ceil (a b d : UInt64) : ClockReplaySafe (Math.mulDiv64Ceil a b d) := by
  unfold Math.mulDiv64Ceil checkedAdd64
  cr_auto
  all_goals exact cr_mulDiv64 _ _ _

theorem cr_applySidePay (m : Ptr) (w : Bool) (d : UInt64) : ClockReplaySafe (applySidePay m w d) := by
  unfold applySidePay winnerGainK Market.get_oiLong Market.get_oiShort Market.get_rawBasisLong
    Market.get_rawBasisShort Market.add_kLong Market.add_kShort Market.sub_kLong Market.sub_kShort checkedMul64
    addU64AtErr addU64At subU64At checkedSub64 checkedAdd64
  cr_auto
  all_goals first | exact cr_mulDiv64 _ _ _ | exact cr_mulDiv64Ceil _ _ _

theorem cr_handleUpdateOracle : ClockReplaySafe (handleUpdateOracle ACC_MEM_LO) := by
  unfold handleUpdateOracle TypedAccounts.Lifecycle.UpdateOracleAccs.unpack AccountView.requireSigner
    AccountView.requireWritable checkOwnedMagic Market.get_status Market.require_oracleAuth
    Market.get_lastOracleSlot Market.get_markPrice Market.get_oiLong Market.get_oiShort
    Market.get_rawBasisLong Market.get_rawBasisShort Market.get_maxMoveBps Market.get_fundingCfg
    Market.get_premiumEwma Market.set_premiumEwma Market.set_markPrice Market.set_lastOracleSlot
    checkMagic checkOwned requireKeyEq unpack2 AccountView.isSigner AccountView.isWritable
    Input.parseStrict2 Input.parse2 Input.numAccounts AccountView.nextCursor AccountView.requireNonDup
    AccountView.readDataU32 AccountView.dataLen
  cr_auto
  all_goals first | exact cr_mulDiv64 _ _ _ | exact cr_mulDiv64Ceil _ _ _ | exact cr_applySidePay _ _ _

/-- Replay the compiled Core `handleUpdateOracle` from the clock-carrying marshaled callee state to the
    top-level `serializeTx` state of a commit of `c`, with identical post-memory. -/
theorem replay_core_updateOracle {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {sMid cs cs' : SvmState}
    {cpiMetas : List TxAccMeta} {cpiSg : List Pubkey} {cpiIx : ByteArray} {coreId : Pubkey}
    (hEq : CoreVaultStateEq cs (serializeTx (commitTx c metas sg sMid) cpiMetas cpiSg cpiIx coreId))
    (hRun : handleUpdateOracle ACC_MEM_LO (withChainClock c cs) = .ok () cs') :
    ∃ t, handleUpdateOracle ACC_MEM_LO (serializeTx (commitTx c metas sg sMid) cpiMetas cpiSg cpiIx coreId) =
      .ok () t ∧ cs'.mem = t.mem :=
  clock_replay cr_handleUpdateOracle hEq hRun

/-- On a valid input whose opcode byte is `UpdateOracle`, `Core.dispatch` is `handleUpdateOracle`. Installing
    the chain sysvars does not change memory, so validity and the opcode byte are those of `cs`. -/
theorem dispatch_updateOracle {c : Chain} {cs cs' : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 1 ≤ ixLen.toNat)
    (hOp : cs.mem (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.updateOracle)
    (hDisp : coreDispatchClock c ACC_MEM_LO cs = .ok () cs') :
    handleUpdateOracle ACC_MEM_LO (withChainClock c cs) = .ok () cs' := by
  have hv' : ValidSerializedInput (withChainClock c cs) ACC_MEM_LO specs ixLen :=
    ⟨hv.aboveAccLo, hv.noWrap, hv.lenLt64, hv.numAccsEq, hv.slotsValid, hv.ixLenEq⟩
  unfold coreDispatchClock Core.dispatch at hDisp
  obtain ⟨⟨n, first, ixS, pid⟩, s1, hP, hRest⟩ := (bind_ok_iff ..).mp hDisp
  rw [hv'.parseIxOnly_valid] at hP
  cases hP
  obtain ⟨_, s2, hReq, hRest2⟩ := (bind_ok_iff ..).mp hRest
  have hGe : (ixLen ≥ 1) := UInt64.le_iff_toNat_le.mpr hLen
  simp only [SolanaM.require, hGe, decide_true, ↓reduceIte] at hReq
  cases hReq
  obtain ⟨op, s3, hLd, hRest3⟩ := (bind_ok_iff ..).mp hRest2
  unfold loadU8 rawLoadU8 SvmState.readU8 at hLd
  rw [u64_add_0] at hLd
  cases hLd
  rw [show (withChainClock c cs).mem = cs.mem from rfl, hOp] at hRest3
  exact by simpa [IxOp.depositCollateral, IxOp.initDex, IxOp.createMarket, IxOp.updateOracle,
    IxOp.initPortfolio] using hRest3

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOracleLinkedCoreOp."
end Percolator.Verify.AbstractOracleLinkedCoreOp
