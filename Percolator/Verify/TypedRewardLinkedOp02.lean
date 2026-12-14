import Percolator.Verify.TypedRewardLinkedCpiEq2
import Percolator.Verify.TypedRewardLinkedOp1Tail
import Percolator.Verify.TypedRewardDbOp2Pres

/-!
Shared pure-step combinators, bidirectional `dispatch` stripping, Op 0 (`handleInitReward`)
impossibility under `CompleteRewardDbInv`, and `targetTokProg ≠ coreProgId` extraction for Ops 2/3.
-/
namespace Percolator.Verify.TypedRewardLinkedOp02

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardAccountDbComplete
open Percolator.Verify.TypedRewardAccountDbOpPres
open Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.TypedRewardFullTrace
open Percolator.Verify.TypedRewardDbFrame
open Percolator.Verify.TypedRewardDbSlotHelpers
open Percolator.Verify.TypedRewardDbEntry
open Percolator.Verify.TypedRewardLinkedDefs
open Percolator.Verify.TypedRewardLinkedOp1Tail
open Percolator.Verify.TypedRewardLinkedStrip
open Percolator.Verify.TypedRewardLinkedStripCpi
open Percolator.Verify.TypedRewardLinkedCpiEq

theorem step_pure {coreProgId : Pubkey} {s : SvmState} {m : SolanaM α} {f : α → SolanaM β}
    (hm : Agnostic m) (hp : PureM m)
    (hf : ∀ a, m s = .ok a s → f a (addLink coreProgId s) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] (f a s)) :
    (m >>= f) (addLink coreProgId s) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] ((m >>= f) s) :=
  step_link hm fun a s' hOk => by
    have hs' := hp.eq_state hOk
    subst hs'
    exact hf a hOk

theorem step_tail {coreProgId : Pubkey} {s : SvmState} {m : SolanaM α} {f : α → SolanaM β}
    (hm : m (addLink coreProgId s) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] (m s))
    (hf : ∀ a, Agnostic (f a)) :
    (m >>= f) (addLink coreProgId s) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] ((m >>= f) s) :=
  bind_link_eq hm fun a s' _ => hf a s' _ _

theorem step_cursor {L : RewardDbLayout} {coreProgId : Pubkey} {c : AccountDb}
    {t : RewardDbTxn} {j : Nat} {f : AccountView → SolanaM β}
    (hb : t.Bound L c) (hj : j < t.metas.length)
    (hf : f (V t c (j + 1)) (addLink coreProgId (t.serialize L c)) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        (f (V t c (j + 1)) (t.serialize L c))) :
    (AccountView.nextCursor (V t c j) >>= f) (addLink coreProgId (t.serialize L c)) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        ((AccountView.nextCursor (V t c j) >>= f) (t.serialize L c)) :=
  step_pure (agnostic_nextCursor _) (PureM.nextCursor _) fun _ hv => by
    rw [(SvmStep.ok.inj (hv.symm.trans (slot_nextCursor hb hj))).1]
    exact hf

theorem pureM_parseIxOnly (p : Ptr) : PureM (parseIxOnly p) := by
  unfold parseIxOnly
  exact PureM.bind (PureM.rawLoadU64 _) fun _ =>
    PureM.bind (PureM.skipAccounts _ _) fun _ =>
    PureM.bind (PureM.rawLoadU64 _) fun _ => PureM.pure _

theorem pureM_checkRewardCfg (cfg : AccountView) (pid : Ptr) : PureM (checkRewardCfg cfg pid) := by
  unfold checkRewardCfg
  exact PureM.bind (PureM.pubkeyEq _ _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.dataLen _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.loadU32 _ _) fun _ => PureM.require _ _

theorem pureM_checkEpochAcc (ep cfg : AccountView) (pid : Ptr) :
    PureM (checkEpochAcc ep cfg pid) := by
  unfold checkEpochAcc
  exact PureM.bind (PureM.pubkeyEq _ _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.dataLen _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.loadU32 _ _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.pubkeyEq _ _) fun _ => PureM.require _ _

theorem pureM_requireNonDup (a : AccountView) : PureM (RewardModule.requireNonDup a) :=
  PureM.requireNonDup a PErr.aliasedAccounts

/-- Peel one unused pure `Agnostic` step in a linked-CPI equivalence proof. -/
macro "peel1_link" : tactic =>
  `(tactic| first
    | with_reducible refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ _ => ?_
    | with_reducible refine step_pure (agnostic_requireNonDup _) (pureM_requireNonDup _) fun _ _ => ?_
    | with_reducible refine step_pure (agnostic_isSigner _) (PureM.isSigner _) fun _ _ => ?_
    | with_reducible refine step_pure (agnostic_isWritable _) (PureM.isWritable _) fun _ _ => ?_
    | with_reducible refine step_pure (agnostic_pubkeyEq _ _) (PureM.pubkeyEq _ _) fun _ _ => ?_
    | with_reducible refine step_pure (agnostic_requireKeyEq _ _ _) (PureM.requireKeyEq _ _ _) fun _ _ => ?_
    | with_reducible refine step_pure (agnostic_lamports _) (PureM.lamports _) fun _ _ => ?_
    | with_reducible refine step_pure (agnostic_checkedAdd64 _ _) (PureM.checkedAdd64 _ _) fun _ _ => ?_
    | with_reducible refine step_pure (agnostic_checkedSub64 _ _ _) (PureM.checkedSub64 _ _ _) fun _ _ => ?_
    | with_reducible refine step_pure (agnostic_loadU64 _ _) (PureM.loadU64 _ _) fun _ _ => ?_
    | with_reducible refine step_pure (agnostic_loadU32 _ _) (PureM.loadU32 _ _) fun _ _ => ?_
    | with_reducible refine step_pure (agnostic_loadU8 _ _) (PureM.loadU8 _ _) fun _ _ => ?_
    | with_reducible refine step_pure (agnostic_nextCursor _) (PureM.nextCursor _) fun _ _ => ?_)

theorem dispatch_op_link_eq {L : RewardDbLayout} {coreProgId : Pubkey} {c : AccountDb}
    {t : RewardDbTxn} {op : UInt8}
    (hb : t.Bound L c) (hop : byteArrayRead t.ix 0 = op)
    (hOp : (if op == 0 then handleInitReward ACC_MEM_LO
      else if op == 1 then handleStartEpoch ACC_MEM_LO
      else if op == 2 then handleSubmitBid ACC_MEM_LO
      else if op == 3 then handleSettleEpoch ACC_MEM_LO
      else if op == 4 then handleClaimQuote ACC_MEM_LO
      else SolanaM.fail PErr.invalidInstruction) (addLink coreProgId (t.serialize L c)) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        ((if op == 0 then handleInitReward ACC_MEM_LO
          else if op == 1 then handleStartEpoch ACC_MEM_LO
          else if op == 2 then handleSubmitBid ACC_MEM_LO
          else if op == 3 then handleSettleEpoch ACC_MEM_LO
          else if op == 4 then handleClaimQuote ACC_MEM_LO
          else SolanaM.fail PErr.invalidInstruction) (t.serialize L c))) :
    RewardModule.dispatch ACC_MEM_LO (serializeLinked t L coreProgId c) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        (RewardModule.dispatch ACC_MEM_LO (t.serialize L c)) := by
  rw [← addLink_serialize]
  unfold RewardModule.dispatch
  refine step_pure (agnostic_parseIxOnly _) (pureM_parseIxOnly _) fun tup hP => ?_
  refine step_pure (agnostic_require _ _) (PureM.require _ _) fun _ hReq => ?_
  refine step_pure (agnostic_loadU8 _ _) (PureM.loadU8 _ _) fun b hRd => ?_
  have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId
    defaultCpiHandler hb.bounds
  have hTup : tup = (UInt64.ofNat (txAccSpecs c t.metas t.signers).length,
      accPtr ACC_MEM_LO (txAccSpecs c t.metas t.signers) 0,
      { ptr := afterAccsPtr ACC_MEM_LO (txAccSpecs c t.metas t.signers) + 8,
        len := UInt64.ofNat t.ix.size },
      afterAccsPtr ACC_MEM_LO (txAccSpecs c t.metas t.signers) + 8 +
        UInt64.ofNat t.ix.size) :=
    (SvmStep.ok.inj (hP.symm.trans hv.parseIxOnly_valid)).1
  have hLen : 1 ≤ UInt64.ofNat t.ix.size := by
    have hR := (require_ok_elim hReq).1
    rw [hTup] at hR
    exact of_decide_eq_true hR
  have hFit : 0 < t.ix.size := by
    cases sz : t.ix.size with
    | zero =>
      rw [sz] at hLen
      exact False.elim ((by decide : ¬ 1 ≤ UInt64.ofNat 0) hLen)
    | succ => omega
  have hRdIx := ChainLiveness.serializeTx_ix_readU8 c t.metas t.signers t.ix L.progId
    hb.bounds 0 hFit
  rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, hop] at hRdIx
  have hB : b = op := by
    unfold loadU8 rawLoadU8 at hRd
    cases hRd
    rw [hTup]
    dsimp only
    rw [u64_add_0]
    have hSerEq : t.serialize L c = serializeTx c t.metas t.signers t.ix L.progId :=
      serializeTxWithCpi_default c t.metas t.signers t.ix L.progId
    rw [hSerEq]
    exact hRdIx
  rw [hB]
  exact hOp

theorem succeedsLinked_iff_of_dispatch_eq {L : RewardDbLayout} {coreProgId : Pubkey}
    {c d : AccountDb} {t : RewardDbTxn}
    (hEq : RewardModule.dispatch ACC_MEM_LO (serializeLinked t L coreProgId c) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        (RewardModule.dispatch ACC_MEM_LO (t.serialize L c))) :
    SucceedsLinked t L coreProgId c d ↔ t.Succeeds L c d := by
  constructor
  · rintro ⟨hCfg, postL, hRunL, hCommitL⟩
    rw [hEq] at hRunL
    obtain ⟨post, hRun, rfl⟩ := mapLink_ok_iff.mp hRunL
    exact ⟨hCfg, post, hRun, hCommitL.trans (commitTx_setLink _ _ _ _ _ _)⟩
  · rintro ⟨hCfg, post, hRun, hCommit⟩
    refine ⟨hCfg, setLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] post, ?_, ?_⟩
    · rw [hEq, hRun]
      rfl
    · rw [commitTx_setLink]
      exact hCommit

theorem op0_linked_impossible {a : Pubkey} {L : RewardDbLayout} {coreProgId : Pubkey}
    {c d : AccountDb} {t : RewardDbTxn}
    (hi : CompleteRewardDbInv a L c) (hb : t.Bound L c) (ho : byteArrayRead t.ix 0 = 0)
    (hOk : SucceedsLinked t L coreProgId c d) : False := by
  obtain ⟨_, u, ok, _⟩ := hOk
  obtain ⟨j⟩ := entryLinked hb ho ok
  have g := (compiled_init_iff j).mp ok
  unfold handleInitReward at g
  svm_symexec g 31
  cases j.parse.symm.trans hparse
  clear g
  have hv := validInput_linked (coreProgId := coreProgId) hb
  obtain ⟨m, hk, hm⟩ := Option.map_eq_some_iff.mp hb.cfg
  obtain ⟨hj, eq⟩ := List.getElem?_eq_some_iff.mp hk
  have nd := nonDup_of_marker_on_validInput hv (k := 0)
    (txAccSpecs_length c t.metas t.signers ▸ hj)
    ((LeanSVM.Verify.requireNonDup_ok_iff _ PErr.aliasedAccounts _ _).mp hrequireNonDup).1
  have hSer : (serializeLinked t L coreProgId c).mem =
      (serializeTx c t.metas t.signers t.ix L.progId).mem := by
    funext x
    rw [serializeLinked_mem]
    have hEq := serializeTxWithCpi_default c t.metas t.signers t.ix L.progId
    exact congrArg (fun st => st.mem x) hEq
  have hLenEq : (serializeLinked t L coreProgId c).readU64 (V t c 0 + ABI.accDataLenOffset) =
      (serializeTx c t.metas t.signers t.ix L.progId).readU64 (V t c 0 + ABI.accDataLenOffset) := by
    unfold SvmState.readU64 SvmState.readU32
    rw [hSer]
  have len := ChainLiveness.serializeTx_slot_accDataLen c t.metas t.signers t.ix L.progId
    hb.bounds hj nd
  have sz : 4 ≤ (c.acctOrEmpty t.metas[0].key).data.size := by
    have hn : UInt64.ofNat (c.acctOrEmpty t.metas[0].key).data.size = RewOff.size :=
      len.symm.trans (hLenEq.symm.trans hreq_4)
    have mm := congrArg UInt64.toNat hn
    rw [UInt64.toNat_ofNat'] at mm
    have h4 : 4 ≤ (c.acctOrEmpty t.metas[0].key).data.size % 2 ^ 64 := by
      rw [mm]
      decide
    exact Nat.le_trans h4 (Nat.mod_le _ _)
  have rd := serializeTx_slot_readU32 c t.metas t.signers t.ix L.progId hb.bounds hj nd 0 sz
  rw [eq, hm] at rd
  have hRdEq : (serializeLinked t L coreProgId c).readU32 ((V t c 0).dataPtr + 0) =
      (serializeTx c t.metas t.signers t.ix L.progId).readU32 ((V t c 0).dataPtr + 0) := by
    unfold SvmState.readU32
    rw [hSer]
  have mg : byteArrayReadU32 (dbData c L.cfgKey) 0 = MAGIC_REWARD := by
    have h := hi.epochs.cfgMagic
    change (byteArrayReadU64 _ 0).toUInt32 = _ at h
    unfold byteArrayReadU64 at h
    have shift (v : UInt64) : (v <<< 32).toUInt32 = 0 := by
      apply UInt32.toBitVec_inj.mp
      simp [UInt64.toBitVec_toUInt32]
    rwa [UInt64.toUInt32_or, UInt32.toUInt32_toUInt64, shift, UInt32.or_zero] at h
  have bad : (0 : UInt32) = MAGIC_REWARD := (hRdEq.symm.trans hreq_5).symm.trans (rd.trans mg)
  exact (by decide : (0 : UInt32) ≠ MAGIC_REWARD) bad

theorem targetTokProg_ne_core {a : Pubkey} {L : RewardDbLayout} {coreProgId : Pubkey}
    {c : AccountDb} {t : RewardDbTxn} {k : Nat}
    (inv : CompleteRewardDbInv a L c) (hDist : CoreProgramIdsDistinct L coreProgId)
    (hb : t.Bound L c) (hk : k < t.metas.length)
    (nd0 : RewardModule.requireNonDup (V t c 0) (t.serialize L c) = .ok () (t.serialize L c))
    (ndk : RewardModule.requireNonDup (V t c k) (t.serialize L c) = .ok () (t.serialize L c))
    (hCfgLen : (t.serialize L c).readU64 (V t c 0 + ABI.accDataLenOffset) = RewOff.size)
    (hEq : readPubkey (t.serialize L c) (V t c k).keyPtr =
      readPubkey (t.serialize L c) ((V t c 0).dataPtr + RewOff.targetTokProg)) :
    accKey (t.serialize L c) (V t c k) ≠ coreProgId ∧
    ACC_MEM_LO.toNat ≤ (V t c k).toNat ∧ (V t c k).toNat + 88 < 2 ^ 64 := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId
    defaultCpiHandler hb.bounds
  obtain ⟨m, hk0, hm0⟩ := Option.map_eq_some_iff.mp hb.cfg
  obtain ⟨h0, eq0⟩ := List.getElem?_eq_some_iff.mp hk0
  have hnd0 := nonDup_of_marker_on_validInput hv (k := 0)
    (txAccSpecs_length c t.metas t.signers ▸ h0)
    ((LeanSVM.Verify.requireNonDup_ok_iff _ PErr.aliasedAccounts _ _).mp nd0).1
  have hndk := nonDup_of_marker_on_validInput hv (k := k)
    (txAccSpecs_length c t.metas t.signers ▸ hk)
    ((LeanSVM.Verify.requireNonDup_ok_iff _ PErr.aliasedAccounts _ _).mp ndk).1
  obtain ⟨loK, hiK, _⟩ := serializeTx_slot_info c t.metas t.signers t.ix L.progId hb.bounds hk hndk
  have hSz0 : (dbData c L.cfgKey).size = RewOff.size.toNat := by
    have hSz := slot_size_eq hb h0 hnd0 hCfgLen
    rw [eq0, hm0] at hSz
    exact hSz
  have hSerEq : t.serialize L c = serializeTx c t.metas t.signers t.ix L.progId :=
    serializeTxWithCpi_default c t.metas t.signers t.ix L.progId
  have hRdCfg : readPubkey (t.serialize L c) ((V t c 0).dataPtr + RewOff.targetTokProg) =
      dbPubkey c L.cfgKey RewOff.targetTokProg := by
    have hRd := serializeTx_slot_readPubkey c t.metas t.signers t.ix L.progId hb.bounds h0 hnd0
      RewOff.targetTokProg.toNat (by
        rw [eq0, hm0]
        change RewOff.targetTokProg.toNat + 32 ≤ (dbData c L.cfgKey).size
        rw [hSz0]
        decide)
    rw [eq0, hm0] at hRd
    rw [hSerEq]
    have hOff : UInt64.ofNat RewOff.targetTokProg.toNat = RewOff.targetTokProg := rfl
    rw [hOff] at hRd
    exact hRd
  have hKeyEq : accKey (t.serialize L c) (V t c k) = dbOwner c L.targetEscrowKey := by
    change readPubkey (t.serialize L c) (V t c k).keyPtr = _
    rw [hEq, hRdCfg, inv.custody.targetProgram]
  have hNe : accKey (t.serialize L c) (V t c k) ≠ coreProgId := by
    rw [hKeyEq]
    rcases inv.accounting.binding.targetOwner with hSpl | h22
    · rw [hSpl]
      exact Ne.symm hDist.2.1
    · rw [h22]
      exact Ne.symm hDist.2.2
  unfold V
  exact ⟨hNe, loK, by omega⟩

end Percolator.Verify.TypedRewardLinkedOp02

#print axioms Percolator.Verify.TypedRewardLinkedOp02.dispatch_op_link_eq
#print axioms Percolator.Verify.TypedRewardLinkedOp02.op0_linked_impossible
#print axioms Percolator.Verify.TypedRewardLinkedOp02.targetTokProg_ne_core
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardLinkedOp02."
