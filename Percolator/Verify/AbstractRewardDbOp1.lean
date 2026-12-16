import Percolator.Verify.AbstractRewardDbPres4
import Percolator.Verify.AbstractRewardDbStartSkip
/-! Execution inversion and `CompleteRewardDbInv` preservation for `op1` (`handleStartEpoch`). -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractRewardDbOp1
open LeanSVM Input Verify MathSpecs CPI DoStep TxForward SvmPeel Percolator RewardModule
open AbstractRewardAccountDb AbstractRewardAccountReadback AbstractRewardAccountTrace AbstractRewardAccountComplete
open AbstractRewardTraceInv TypedRewardCompiledTrace AbstractRewardFullTrace AbstractRewardDbWorld
open AbstractRewardDbPres4 AbstractRewardDbLocal AbstractRewardDbSlots AbstractRewardDbStartSkip
theorem startEpochStores_tight {s t : SvmState} {cfg ep : AccountView} {slot endSlot newId pot roll virt : UInt64}
    (cfgValid : SpanValid cfg.dataPtr 400) (epValid : SpanValid ep.dataPtr 112)
    (cfgKeyValid : SpanValid cfg.keyPtr 32) (epKeyValid : SpanValid ep.keyPtr 32)
    (separate : spansDisjoint cfg.dataPtr 400 ep.dataPtr 112) (disjCK : spansDisjoint ep.dataPtr 112 cfg.keyPtr 32)
    (disjEK1 : spansDisjoint cfg.dataPtr 400 ep.keyPtr 32) (disjEK2 : spansDisjoint ep.dataPtr 112 ep.keyPtr 32)
    (run : startEpochStores cfg ep slot endSlot newId pot roll virt s = .ok () t) :
    MemStackOr s t (fun x => inSpan (cfg.dataPtr + 296) 80 x ∨ inSpan ep.dataPtr 112 x) ∧
    t.readU32 (ep.dataPtr + EpochOff.magic) = MAGIC_EPOCH ∧
    readPubkey t (ep.dataPtr + EpochOff.cfg) = readPubkey s cfg.keyPtr ∧
    readPubkey t (cfg.dataPtr + RewOff.activeEpochAcc) = readPubkey s ep.keyPtr := by
  unfold startEpochStores at run
  svm_symexec run
  have hC : (400 : UInt64).toNat = 400 ∧ (112 : UInt64).toNat = 112 ∧ (296 : UInt64).toNat = 296 ∧
      (32 : UInt64).toNat = 32 ∧ EpochOff.cfg.toNat = 8 ∧ RewOff.activeEpochAcc.toNat = 296 := by decide
  have hEpCfg1 : readPubkey s₄ (ep.dataPtr + EpochOff.cfg) = readPubkey s₃ cfg.keyPtr :=
    have h1 := epValid.field_noWrap (off := EpochOff.cfg) (w := 32) (by decide)
    pubkeyCopy_read (spDisj hC.2.2.2.1 hC.2.2.2.1 (by unfold spansDisjoint at disjCK
                                                      rw [h1.1, hC.2.2.2.2.1]
                                                      omega)) h1.2.1 (Nat.le_of_lt cfgKeyValid.2) hcopy
  have hAct1 : readPubkey s₁₀ (cfg.dataPtr + RewOff.activeEpochAcc) = readPubkey s₉ ep.keyPtr :=
    have h1 := cfgValid.field_noWrap (off := RewOff.activeEpochAcc) (w := 32) (by decide)
    pubkeyCopy_read (spDisj hC.2.2.2.1 hC.2.2.2.1 (by unfold spansDisjoint at disjEK1
                                                      rw [h1.1, hC.2.2.2.2.2]
                                                      omega)) h1.2.1 (Nat.le_of_lt epKeyValid.2) hcopy_1
  exact ⟨by svm_pres_close, by svm_pres_close,
    (by svm_pres_close : readPubkey t _ = readPubkey s₄ _).trans (hEpCfg1.trans (by svm_pres_close)),
    (by svm_pres_close : readPubkey t _ = readPubkey s₁₀ _).trans (hAct1.trans (by svm_pres_close))⟩
theorem startEpochTail_tight_any {s t : SvmState} {cfg ep : AccountView} {terminal : Bool} {pulled : UInt64}
    (room : StackRoom s 57) (cfgValid : SpanValid cfg.dataPtr 400) (epValid : SpanValid ep.dataPtr 112)
    (cfgKeyValid : SpanValid cfg.keyPtr 32) (epKeyValid : SpanValid ep.keyPtr 32)
    (separate : spansDisjoint cfg.dataPtr 400 ep.dataPtr 112) (disjCK : spansDisjoint ep.dataPtr 112 cfg.keyPtr 32)
    (disjEK1 : spansDisjoint cfg.dataPtr 400 ep.keyPtr 32) (disjEK2 : spansDisjoint ep.dataPtr 112 ep.keyPtr 32)
    (run : startEpochTail cfg ep terminal pulled s = .ok () t) :
    MemStackOr s t (fun x => inSpan (cfg.dataPtr + 296) 80 x ∨ inSpan ep.dataPtr 112 x) ∧
    t.readU32 (ep.dataPtr + EpochOff.magic) = MAGIC_EPOCH ∧
    readPubkey t (ep.dataPtr + EpochOff.cfg) = readPubkey s cfg.keyPtr ∧
    readPubkey t (cfg.dataPtr + RewOff.activeEpochAcc) = readPubkey s ep.keyPtr ∧
    (t.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat + (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
    (s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + pulled.toNat ∧
    readEpoch t ep [] = ⟨(t.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat, 0,
    (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat, 0, 0, 0, []⟩ ∧
    t.readU8 (ep.dataPtr + EpochOff.settled) = 0 := by
  obtain ⟨_, _, virt, _, hPot, hRoll, hEp, hFlag⟩ := startEpochTail_capped_accounting cfgValid epValid separate run
  have hPotLe := hPot ▸ Nat.min_le_left _ _
  have hCons : (t.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat +
      (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
      (s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + pulled.toNat := by
    rw [hRoll]
    omega
  have hEpEq : readEpoch t ep [] = ⟨(t.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat, 0,
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat, 0, 0, 0, []⟩ := by
    have hv : (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat = virt.toNat := congrArg Epoch.virtBids hEp
    rwa [hv]
  unfold startEpochTail at run
  svm_symexec run
  obtain ⟨_, afterCap, capRun, run⟩ := SymExec.step_bind run
  obtain ⟨capFrame, capStack⟩ := maxEpochPot_frame (room.mono (by decide)) capRun
  have capRoom : StackRoom afterCap 49 := capStack.room_after (room.mono (by decide))
  rcases (do_ite_ok_iff ..).mp run with ⟨_, run⟩ | ⟨_, run⟩
  · obtain ⟨_, afterVirt, virtRun, run⟩ := SymExec.step_bind run
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp virtRun
    svm_symexec run
    obtain ⟨_, afterClock, clockRun, run⟩ := SymExec.step_bind run
    obtain ⟨clockFrame, _⟩ := getSlot_frame (capRoom.mono (by decide)) clockRun
    svm_symexec run 3
    obtain ⟨_, mg, ec, ac⟩ := startEpochStores_tight cfgValid epValid cfgKeyValid epKeyValid
      separate disjCK disjEK1 disjEK2 run
    exact ⟨by svm_pres_close, mg, ec.trans (by svm_pres_close), ac.trans (by svm_pres_close), hCons, hEpEq, hFlag⟩
  · obtain ⟨_, afterVirt, virtRun, run⟩ := SymExec.step_bind run
    obtain ⟨virtFrame, virtStack⟩ := computeVirtBids_frame (capRoom.mono (by decide)) virtRun
    svm_symexec run
    obtain ⟨_, afterClock, clockRun, run⟩ := SymExec.step_bind run
    obtain ⟨clockFrame, _⟩ := getSlot_frame (virtStack.room_after (capRoom.mono (by decide))) clockRun
    svm_symexec run 3
    obtain ⟨_, mg, ec, ac⟩ := startEpochStores_tight cfgValid epValid cfgKeyValid epKeyValid
      separate disjCK disjEK1 disjEK2 run
    exact ⟨by svm_pres_close, mg, ec.trans (by svm_pres_close), ac.trans (by svm_pres_close), hCons, hEpEq, hFlag⟩
theorem mask1_and_obs1 {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb} {t : RewardDbTxn} {u : SvmState}
    (h : Run a L c d t 1) (ep : AtKey t 1 e) (ok : RewardModule.dispatch ACC_MEM_LO (t.serialize L c) = .ok () u)
    (eq : d = commitTx c t.metas t.signers u) : Frame c d (edits L c 1 e e) ∧ D1 L c d e := by
  have ⟨_, _, ho, hb, _⟩ := h
  obtain ⟨j⟩ := entry hb ho ok
  have hg := (compiled_start_iff j).mp ok
  unfold handleStartEpoch checkRewardCfg at hg
  simp only [bind_assoc] at hg
  svm_symexec hg
  cases j.parse.symm.trans hparse
  have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId defaultCpiHandler hb.bounds
  have hl : 10 ≤ t.metas.length := slot_len_ge hb j.parse (by decide) hreq
  have j0 : 0 < t.metas.length := by omega
  have j1 : 1 < t.metas.length := by omega
  have k0 : (t.metas[0]'j0).key = L.cfgKey := slot_AtKey j0 hb.cfg
  have k1 : (t.metas[1]'j1).key = e := slot_AtKey j1 ep
  cases (hv.nextCursor_at (txAccSpecs_length c t.metas t.signers ▸ j0)).symm.trans hcursor
  have nd0 := slot_nonDup hb j0 hrequireNonDup
  have nd1 := slot_nonDup hb j1 hrequireNonDup_1
  have w0 : metaIsWritable t.metas L.cfgKey = true := k0 ▸ slot_writable hb j0 nd0 hreq_1
  have w1 : metaIsWritable t.metas e = true := k1 ▸ slot_writable hb j1 nd1 hreq_2
  have sz0 : (dbData c L.cfgKey).size = 400 := k0 ▸ slot_size_eq hb j0 nd0 hreq_4
  have sz1 : (dbData c e).size = 112 := k1 ▸ slot_size_eq hb j1 nd1 hreq_7
  have own1 : dbOwner c e = L.progId := (k1 ▸ slot_owner hb j1 nd1).symm.trans (hreq_6.trans (slot_progId hb j.parse))
  have blank1 : magic c e = 0 := by
    have hrd := k1 ▸ slot_magic_eq hb j1 nd1 (fitSz (k1 ▸ sz1) (by decide))
    change (t.serialize L c).readU32 ((V t c 1).dataPtr + 0) = 0 at hreq_8
    rw [UInt64.add_zero] at hreq_8
    exact hrd.symm.trans hreq_8
  obtain ⟨_, tail⟩ := startSkip hb ho ok
  obtain ⟨hLo0, hHi0⟩ := slot_bounds hb j0 nd0
  obtain ⟨hLo1, hHi1⟩ := slot_bounds hb j1 nd1
  have disj01 := disj_nd hb j0 j1 (by decide) nd0 nd1
  rw [k0, sz0] at hHi0 disj01
  rw [k1, sz1] at hHi1 disj01
  have hD0 := slot_dPtr hb j0 nd0
  have hD1 := slot_dPtr hb j1 nd1
  have hK0 := slot_kPtr hb j0 nd0
  have hK1 := slot_kPtr hb j1 nd1
  have hC : (400 : UInt64).toNat = 400 ∧ (112 : UInt64).toNat = 112 ∧ (296 : UInt64).toNat = 296 ∧
      (32 : UInt64).toNat = 32 ∧ (80 : UInt64).toNat = 80 := by decide
  have hLoAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨hMem, hMg, hEpCfg, hActKey, hCons, hEpEq, hSett⟩ := startEpochTail_tight_any (stackRoom_ser (by decide))
    (spVal rfl (by omega) (by omega)) (spVal rfl (by omega) (by omega))
    (spVal rfl (by omega) (by omega)) (spVal rfl (by omega) (by omega))
    (spDisj hC.1 hC.2.1 (by omega)) (spDisj hC.2.1 hC.2.2.2.1 (by omega))
    (spDisj hC.1 hC.2.2.2.1 (by omega)) (spDisj hC.2.1 hC.2.2.2.1 (by omega)) tail
  have hLoc : Local t c u (edits L c 1 e e) := local_of_allowed hb fun x hx => hMem x (by
    have hxLo := allow_lo hx
    rintro (hSt | hCfg | hEp)
    · omega
    · have := inSp hCfg
      have := addConst (p := (V t c 0).dataPtr) (c := 296) (n := 296) rfl (by omega)
      exact allow_u j0 nd0 k0 sz0 hx (by omega) (by omega)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, by omega, by omega⟩⟩))))
    · have := inSp hEp
      exact allow_u j1 nd1 k1 sz1 hx (by omega) (by omega)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))))))
  have hFr : Frame c d (edits L c 1 e e) := eq ▸ liftFrame hLoc
  have hSz0U := (hLoc L.cfgKey (V t c 0) ⟨0, j0, k0, nd0, rfl⟩ w0).2.1
  have hSz1U := (hLoc e (V t c 1) ⟨1, j1, k1, nd1, rfl⟩ w1).2.1
  have hPreRoll : ((t.serialize L c).readU64 ((V t c 0).dataPtr + RewOff.rolloverQuote)).toNat = R L c :=
    congrArg UInt64.toNat (k0 ▸ slot_readU64 (off := RewOff.rolloverQuote) hb j0 nd0 (fitSz (k0 ▸ sz0) (by decide)))
  have hActQ : (u.readU64 ((V t c 0).dataPtr + RewOff.activeQuote)).toNat = A L d :=
    congrArg UInt64.toNat (eq ▸ commit_dbWord hb j0 k0 nd0 w0 hSz0U (fitSz sz0 (by decide))).symm
  have hRollQ : (u.readU64 ((V t c 0).dataPtr + RewOff.rolloverQuote)).toNat = R L d :=
    congrArg UInt64.toNat (eq ▸ commit_dbWord hb j0 k0 nd0 w0 hSz0U (fitSz sz0 (by decide))).symm
  have hEpk (off : UInt64) (hf : off.toNat + 8 ≤ 112) : dbWord d e off = u.readU64 ((V t c 1).dataPtr + off) :=
    eq ▸ commit_dbWord hb j1 k1 nd1 w1 hSz1U (fitSz sz1 hf)
  refine ⟨hFr, own1, blank1,
    by simpa [magic, EpochOff.magic, hEpk 0 (by decide), UInt64.add_zero, readU64_toUInt32] using hMg,
    (eq ▸ commit_dbPubkey (off := EpochOff.cfg) hb j1 k1 nd1 w1 hSz1U (fitSz sz1 (by decide)) (by decide)).trans
      (hEpCfg.trans (k0 ▸ slot_key hb j0 nd0)),
    (eq ▸ commit_dbByte (off := EpochOff.settled) j1 k1 nd1 w1 hSz1U (fitSz sz1 (by decide))).trans hSett,
    (eq ▸ commit_dbPubkey (off := RewOff.activeEpochAcc) hb j0 k0 nd0 w0 hSz0U
      (fitSz sz0 (by decide)) (by decide)).trans (hActKey.trans (k1 ▸ slot_key hb j1 nd1)),
    (congrArg UInt64.toNat (hEpk EpochOff.quotePot (by decide))).trans ((congrArg Epoch.quotePot hEpEq).trans hActQ),
    (congrArg UInt64.toNat (hEpk EpochOff.totalBids (by decide))).trans (congrArg Epoch.totalBids hEpEq),
    (congrArg UInt64.toNat (hEpk EpochOff.claimedBids (by decide))).trans (congrArg Epoch.claimedBids hEpEq),
    (congrArg UInt64.toNat (hEpk EpochOff.claimedQuote (by decide))).trans (congrArg Epoch.claimedQuote hEpEq),
    by rw [← hActQ, ← hRollQ, ← hPreRoll]
       simpa only [UInt64.toNat_zero, Nat.add_zero] using hCons⟩
theorem op1 {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb} {t : RewardDbTxn} (h : Run a L c d t 1)
    (ep : AtKey t 1 e) (idle : L.activeEpoch? = none) (fresh : e ∉ L.settledEpochs.map Prod.fst) :
    CompleteRewardDbInv a (L.start e) d := by
  obtain ⟨u, ok, eq⟩ := h.2.2.2.2.2
  obtain ⟨fr, obs⟩ := mask1_and_obs1 h ep ok eq
  exact AbstractRewardStep.preserves_inv h.1 (.op1 e idle fresh fr obs)
end Percolator.Verify.AbstractRewardDbOp1
open Lean Elab Command in #eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardDbOp1."
