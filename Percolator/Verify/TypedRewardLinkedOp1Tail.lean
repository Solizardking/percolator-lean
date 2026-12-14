import Percolator.Verify.TypedRewardDbOp1Tail
import Percolator.Verify.TypedRewardLinkedCpiFrame
import LeanSVM.Verify.LinkedCpiAuto

/-!
Generalizes `startEpochTail_tight` to arbitrary `pulled : UInt64` and provides linked-CPI entry
and prefix decomposition (`entryLinked`, `linkedStartPrefix`) for `handleStartEpoch` (op 1).
-/
namespace Percolator.Verify.TypedRewardLinkedOp1Tail

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.LinkedCpiAuto
open LeanSVM.AccountView
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardTraceInv
open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.TypedRewardFullTrace
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbOp1Tail
open Percolator.Verify.TypedRewardLinkedDefs

/-- `ValidSerializedInput` lifts directly to `serializeLinked` (same memory as `serializeTxWithCpi`). -/
theorem validInput_linked {L : RewardDbLayout} {coreProgId : Pubkey} {c : AccountDb}
    {t : RewardDbTxn} (hb : t.Bound L c) :
    ValidSerializedInput (serializeLinked t L coreProgId c) ACC_MEM_LO
      (txAccSpecs c t.metas t.signers) (UInt64.ofNat t.ix.size) :=
  serializeTxWithLinkedCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId
    (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] hb.bounds

/-- `DispatchAt` recovery on `serializeLinked` (identical memory to `t.serialize L c`). -/
theorem entryLinked {L : RewardDbLayout} {coreProgId : Pubkey} {c : AccountDb}
    {t : RewardDbTxn} {u : SvmState} {op : UInt8}
    (hb : t.Bound L c) (ho : byteArrayRead t.ix 0 = op)
    (ok : RewardModule.dispatch ACC_MEM_LO (serializeLinked t L coreProgId c) = .ok () u) :
    Nonempty (DispatchAt ACC_MEM_LO (serializeLinked t L coreProgId c) (V t c 0) op) := by
  have hv := validInput_linked (coreProgId := coreProgId) hb
  have hp := hv.parseIxOnly_valid
  have len : 1 ≤ UInt64.ofNat t.ix.size := by
    unfold RewardModule.dispatch at ok
    svm_symexec ok 2
    cases hp.symm.trans hparse
    exact hreq
  refine ⟨⟨_, _, _, hp, decide_eq_true len, ?_⟩⟩
  have fit : 0 < t.ix.size := by
    cases sz : t.ix.size with
    | zero =>
      rw [sz] at len
      exact False.elim ((by decide : ¬ 1 ≤ UInt64.ofNat 0) len)
    | succ => omega
  have rd := ChainLiveness.serializeTx_ix_readU8 c t.metas t.signers t.ix L.progId
    hb.bounds 0 fit
  rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, ho] at rd
  have hMem := serializeLinked_mem t L coreProgId c
  change (serializeLinked t L coreProgId c).mem _ = op
  rw [congrFun hMem _]
  exact rd

/-- Tight memory write frame and field postconditions for `startEpochTail` at arbitrary
`pulled : UInt64`. -/
theorem startEpochTail_tight_any {s t : SvmState} {cfg ep : AccountView}
    {terminal : Bool} {pulled : UInt64}
    (room : MathSpecs.StackRoom s 57)
    (cfgValid : SpanValid cfg.dataPtr 400) (epValid : SpanValid ep.dataPtr 112)
    (cfgKeyValid : SpanValid cfg.keyPtr 32) (epKeyValid : SpanValid ep.keyPtr 32)
    (separate : spansDisjoint cfg.dataPtr 400 ep.dataPtr 112)
    (disjCK : spansDisjoint ep.dataPtr 112 cfg.keyPtr 32)
    (disjEK1 : spansDisjoint cfg.dataPtr 400 ep.keyPtr 32)
    (disjEK2 : spansDisjoint ep.dataPtr 112 ep.keyPtr 32)
    (run : startEpochTail cfg ep terminal pulled s = .ok () t) :
    MemStackOr s t (fun x => inSpan (cfg.dataPtr + 296) 80 x ∨ inSpan ep.dataPtr 112 x) ∧
    t.readU32 (ep.dataPtr + EpochOff.magic) = MAGIC_EPOCH ∧
    readPubkey t (ep.dataPtr + EpochOff.cfg) = readPubkey s cfg.keyPtr ∧
    readPubkey t (cfg.dataPtr + RewOff.activeEpochAcc) = readPubkey s ep.keyPtr ∧
    (t.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat +
      (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
      (s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + pulled.toNat ∧
    readEpoch t ep [] =
      ⟨(t.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat, 0,
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat, 0, 0, 0, []⟩ ∧
    t.readU8 (ep.dataPtr + EpochOff.settled) = 0 :=
  TypedRewardDbOp1Tail.startEpochTail_tight_any room cfgValid epValid cfgKeyValid epKeyValid
    separate disjCK disjEK1 disjEK2 run

/-- Prefix decomposition of `handleStartEpoch` retaining account-memory preservation,
caller slot privileges, and `quoteVault` key binding into the `cpiClaimReward` branch. -/
theorem linkedStartPrefix {s t : SvmState} {cfg : AccountView}
    (j : DispatchAt ACC_MEM_LO s cfg 1) (room : MathSpecs.StackRoom s 745)
    (run : RewardModule.dispatch ACC_MEM_LO s = .ok () t) :
    ∃ (ep dex mkt auth mint vault dest tok prog : AccountView) (z : SvmState)
      (pulled : UInt64) (terminal : Bool),
      nextCursor cfg s = .ok ep s ∧ nextCursor ep s = .ok dex s ∧
      nextCursor dex s = .ok mkt s ∧ nextCursor mkt s = .ok auth s ∧
      nextCursor auth s = .ok mint s ∧ nextCursor mint s = .ok vault s ∧
      nextCursor vault s = .ok dest s ∧ nextCursor dest s = .ok tok s ∧
      nextCursor tok s = .ok prog s ∧
      (∀ v ∈ [cfg, ep, dex, mkt, auth, mint, vault, dest, tok, prog],
        RewardModule.requireNonDup v s = .ok () s) ∧
      10 ≤ j.n ∧
      accKey s dest = readPubkey s (cfg.dataPtr + RewOff.quoteVault) ∧
      startEpochTail cfg ep terminal pulled z = .ok () t ∧
      ((z = s ∧ pulled = 0) ∨
        ∃ (prep : SvmState) (table amount : UInt64) (bump : UInt8),
          prep.cpiHandler = s.cpiHandler ∧
          prep.callerSlotPrivileges = s.callerSlotPrivileges ∧
          StackStep s prep 56 ∧
          (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → prep.mem x = s.mem x) ∧
          [prep.readU64 (table + 0), prep.readU64 (table + 8), prep.readU64 (table + 16),
            prep.readU64 (table + 24), prep.readU64 (table + 32), prep.readU64 (table + 40),
            prep.readU64 (table + 48)] = [dex, mkt, auth, mint, vault, dest, tok] ∧
          cpiClaimReward prog table amount cfg.keyPtr bump prep = .ok () z ∧
          (splBalance z dest).toNat = (splBalance s dest).toNat + pulled.toNat) := by
  have h := (compiled_start_iff j).mp run
  unfold handleStartEpoch checkRewardCfg at h
  simp only [bind_assoc] at h
  svm_symexec h
  cases j.parse.symm.trans hparse
  have nd : ∀ v ∈ [cfg, epochAcc, dex, mkt, rewAuthPda, quoteMint, dexVault, quoteVault,
      quoteTokProg, percProg], RewardModule.requireNonDup v s = .ok () s := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro v (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals assumption
  have hDestKey : accKey s quoteVault = readPubkey s (cfg.dataPtr + RewOff.quoteVault) :=
    hreq_14
  rcases (do_ite_ok_iff ..).mp h with ⟨live, h⟩ | ⟨closed, h⟩
  · svm_symexec h
    rcases (do_ite_ok_iff ..).mp h with ⟨magic, h⟩ | ⟨tombstone, h⟩
    · svm_symexec h
      rcases (do_ite_ok_iff ..).mp h with ⟨accrued, h⟩ | ⟨empty, h⟩
      · svm_symexec h 10
        obtain ⟨_, z, claim, h⟩ := SymExec.step_bind h
        svm_symexec h 2
        refine ⟨_, _, _, _, _, _, _, _, _, z, _, _, hcursor, hcursor_1, hcursor_2,
          hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, nd, hreq, hDestKey,
          h, Or.inr ?_⟩
        refine ⟨_, _, _, _, ?_, ?_, ?_, ?_, ?_, claim, ?_⟩
        · subst_vars
          rfl
        · subst_vars
          rfl
        · svm_pres_close
        · intro x hx
          have hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat := room.2
          have hSpLo : 56 ≤ s.stackSp.toNat := by
            have := room.1
            omega
          svm_pres_close
        · congr 1
          all_goals svm_pres_close
        · change (z.readU64 (dataPtr quoteVault + 64)).toNat =
            (s.readU64 (dataPtr quoteVault + 64)).toNat +
              (z.readU64 (dataPtr quoteVault + 64) - s.readU64 (dataPtr quoteVault + 64)).toNat
          rw [u64_sub_toNat_noWrap hsub]
          omega
      · refine ⟨_, _, _, _, _, _, _, _, _, s, 0, _, hcursor, hcursor_1, hcursor_2,
          hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, nd, hreq, hDestKey,
          h, Or.inl ⟨rfl, rfl⟩⟩
    · svm_symexec h
      refine ⟨_, _, _, _, _, _, _, _, _, s, 0, _, hcursor, hcursor_1, hcursor_2,
        hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, nd, hreq, hDestKey,
        h, Or.inl ⟨rfl, rfl⟩⟩
  · svm_symexec h
    refine ⟨_, _, _, _, _, _, _, _, _, s, 0, _, hcursor, hcursor_1, hcursor_2,
      hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, nd, hreq, hDestKey,
      h, Or.inl ⟨rfl, rfl⟩⟩

end Percolator.Verify.TypedRewardLinkedOp1Tail

#print axioms Percolator.Verify.TypedRewardLinkedOp1Tail.entryLinked
#print axioms Percolator.Verify.TypedRewardLinkedOp1Tail.startEpochTail_tight_any
#print axioms Percolator.Verify.TypedRewardLinkedOp1Tail.linkedStartPrefix
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardLinkedOp1Tail."
