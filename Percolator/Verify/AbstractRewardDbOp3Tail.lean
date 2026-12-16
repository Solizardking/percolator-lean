import Percolator.Verify.AbstractRewardDbOp2Tail
/-! Tail framing (`settleTail2_spec`) and prefix inversion (`op3_pre`) for `op3` (`handleSettleEpoch`). -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractRewardDbOp3Tail
open LeanSVM Input Verify MathSpecs CPI DoStep TxForward SvmPeel SlotFrameAuto Percolator RewardModule
open AbstractRewardAccountDb AbstractRewardAccountReadback AbstractRewardAccountTrace AbstractRewardAccountComplete
open TypedRewardCompiledTrace AbstractRewardSettleAndTrace AbstractRewardDbWorld AbstractRewardDbLocal
open AbstractRewardDbSlots
theorem nextReserveRateU64_acc_eq {prevRate Q B Bv v : UInt64} {s t : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : nextReserveRateU64 prevRate Q B Bv s = .ok v t) :
    ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x := by
  have hHiAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  unfold nextReserveRateU64 at run
  split at run
  · split at run
    · cases run
      exact fun _ _ => rfl
    · obtain ⟨q, _, hmd, hret⟩ := SymExec.step_bind run
      cases hret
      rcases mulDiv64_state_eq B POS_SCALE Q q s t hmd with rfl | rfl
      · exact fun _ _ => rfl
      · intro x hx
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hSub : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := by rw [u64_sub_toNat_noWrap (by omega), h8]
        have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
        exact mem_writeU64_outside_span _ _ _ _ (by omega) (by
          unfold inSpan
          omega)
  · dsimp only at run
    repeat' split at run
    all_goals cases run
    all_goals exact fun _ _ => rfl
theorem settleTail2_spec {cfg ep : AccountView} {epId qPot tot virt qp : UInt64} {s t : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCfgLo : ACC_MEM_LO.toNat ≤ cfg.dataPtr.toNat)
    (cfgV : SpanValid cfg.dataPtr 400) (epV : SpanValid ep.dataPtr 112)
    (dCE : spansDisjoint cfg.dataPtr 400 ep.dataPtr 112)
    (run : settleTail2 cfg ep epId qPot tot virt qp s = .ok () t) :
    qp.toNat ≤ qPot.toNat ∧ t.mem (ep.dataPtr + EpochOff.settled) = 1 ∧
    t.readU64 (ep.dataPtr + EpochOff.quotePaid) = qp ∧ t.readU64 (cfg.dataPtr + RewOff.activeQuote) = 0 ∧
    (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
    (s.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat + (qPot.toNat - qp.toNat) ∧
    (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat =
    (s.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat + qp.toNat ∧
    (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → x ≠ ep.dataPtr + EpochOff.settled →
    ¬ inSpan (ep.dataPtr + EpochOff.quotePaid) 8 x → ¬ inSpan (cfg.dataPtr + 344) 56 x → t.mem x = s.mem x) := by
  unfold settleTail2 at run
  svm_symexec run 2
  obtain ⟨_, m, hRate, run⟩ := SymExec.step_bind run
  have hRateMem := nextReserveRateU64_acc_eq hSpLo hSpHi hRate
  svm_symexec run
  have hSubNat := u64_sub_toNat_noWrap hsub
  have hRollAdd := u64_add_toNat_noWrap hadd
  have hPendAdd := u64_add_toNat_noWrap hadd_1
  have hC : (400 : UInt64).toNat = 400 ∧ (112 : UInt64).toNat = 112 ∧ (56 : UInt64).toNat = 56 ∧
      (8 : UInt64).toNat = 8 := by decide
  have hCfgNW : cfg.dataPtr.toNat + 400 < 2 ^ 64 := hC.1 ▸ cfgV.2
  have hEpNW : ep.dataPtr.toNat + 112 < 2 ^ 64 := hC.2.1 ▸ epV.2
  have hCE : cfg.dataPtr.toNat + 400 ≤ ep.dataPtr.toNat ∨ ep.dataPtr.toNat + 112 ≤ cfg.dataPtr.toNat := by
    unfold spansDisjoint at dCE
    omega
  have skip64 {st : SvmState} {p q v : UInt64} (hp : p.toNat + 8 ≤ 2 ^ 64)
      (hq : q.toNat + 8 ≤ 2 ^ 64) (hd : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) :
      (st.writeU64 p v).readU64 q = st.readU64 q :=
    readU64_writeU64_disjoint_span _ _ _ _ hp hq (spDisj hC.2.2.2 hC.2.2.2 hd)
  have hEp4 := addConst (p := ep.dataPtr) (c := EpochOff.settled) (n := 4) rfl (by omega)
  have hEp72 := addConst (p := ep.dataPtr) (c := EpochOff.quotePaid) (n := 72) rfl (by omega)
  have hC344 := addConst (p := cfg.dataPtr) (c := RewOff.reserveRateE6) (n := 344) rfl (by omega)
  have hC360 := addConst (p := cfg.dataPtr) (c := RewOff.activeQuote) (n := 360) rfl (by omega)
  have hC368 := addConst (p := cfg.dataPtr) (c := RewOff.rolloverQuote) (n := 368) rfl (by omega)
  have hC376 := addConst (p := cfg.dataPtr) (c := RewOff.pendingClaims) (n := 376) rfl (by omega)
  have hC384 := addConst (p := cfg.dataPtr) (c := RewOff.totalQuoteSpent) (n := 384) rfl (by omega)
  have hC392 := addConst (p := cfg.dataPtr) (c := RewOff.totalTargetBurned) (n := 392) rfl (by omega)
  have hNotC {off : UInt64} {k : Nat} (ho : (cfg.dataPtr + off).toNat = cfg.dataPtr.toNat + k)
      (hk1 : 344 ≤ k) (hk2 : k + 8 ≤ 400) (x : Ptr) (hxC : ¬ inSpan (cfg.dataPtr + 344) 56 x) :
      ¬ inSpan (cfg.dataPtr + off) 8 x := fun hin => hxC (by
    have := inSp hin
    have : (cfg.dataPtr + 344).toNat = cfg.dataPtr.toNat + 344 := hC344
    unfold inSpan
    omega)
  have hA2 (x : Ptr) (hxC : ¬ inSpan (cfg.dataPtr + 344) 56 x) : t.mem x = m₂.mem x := by
    rw [congrFun hlog_1 x,
      hm₈, mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC hC344 (by decide) (by decide) x hxC),
      hm₇, mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC hC392 (by decide) (by decide) x hxC),
      hm₆, mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC hC384 (by decide) (by decide) x hxC),
      hm₅, mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC hC376 (by decide) (by decide) x hxC),
      hm₄, mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC hC368 (by decide) (by decide) x hxC),
      hm₃, mem_writeU64_outside_span _ _ _ _ (by omega) (hNotC hC360 (by decide) (by decide) x hxC)]
  have hA4 (q : Ptr) (nq : Nat) (hq : q.toNat = nq) (hnw : nq + 8 ≤ 2 ^ 64) (hb : nq + 8 ≤ cfg.dataPtr.toNat + 376)
      (hd0 : nq + 8 ≤ cfg.dataPtr.toNat + 344 ∨ cfg.dataPtr.toNat + 352 ≤ nq) : t.readU64 q = m₅.readU64 q := by
    rw [readU64_eq_of_mem_eq (fun _ _ => congrFun hlog_1 _), hm₈, skip64 (by omega) (by omega) (by omega),
      hm₇, skip64 (by omega) (by omega) (by omega), hm₆, skip64 (by omega) (by omega) (by omega)]
  have hPreC {off : UInt64} {k : Nat} (ho : (cfg.dataPtr + off).toNat = cfg.dataPtr.toNat + k)
      (hk : 368 ≤ k ∧ k + 8 ≤ 400) : m₃.readU64 (cfg.dataPtr + off) = s.readU64 (cfg.dataPtr + off) :=
    u64_eq_of_range (by omega) fun x h1 h2 => by
      have hNe4 : x ≠ ep.dataPtr + EpochOff.settled := fun hEq => by
        have := congrArg UInt64.toNat hEq
        omega
      rw [hm₃, mem_writeU64_outside_span _ _ _ _ (by omega) (by
          unfold inSpan
          omega),
        hm₂, mem_writeU64_outside_span _ _ _ _ (by omega) (by
          unfold inSpan
          omega), hm₁]
      unfold SvmState.writeU8
      dsimp only
      rw [ite_eq_right fun h => hNe4 (eq_of_beq h)]
      exact hRateMem x (by omega)
  have hRollPre := hPreC hC368 (by decide)
  have hPendPre := hPreC hC376 (by decide)
  refine ⟨UInt64.le_iff_toNat_le.mp hsub, ?_, ?_, ?_, ?_, ?_, fun x hx h4 h72 hC => ?_⟩
  · have : (cfg.dataPtr + 344).toNat = cfg.dataPtr.toNat + 344 := hC344
    rw [hA2 _ (fun hin => by
        have := inSp hin
        omega), hm₂, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hin => by
        have := inSp hin
        omega), hm₁]
    simp [SvmState.writeU8]
  · rw [u64_eq_of_range (by omega) fun x h1 h2 => hA2 x (outSp hC344 hC.2.2.1 (by omega) h1 h2),
      hm₂, SvmState.readU64_writeU64_same]
  · rw [hA4 _ _ hC360 (by omega) (by omega) (by omega), hm₅, skip64 (by omega) (by omega) (by omega),
      hm₄, skip64 (by omega) (by omega) (by omega), hm₃, SvmState.readU64_writeU64_same]
  · rw [hA4 _ _ hC368 (by omega) (by omega) (by omega), hm₅, skip64 (by omega) (by omega) (by omega),
      hm₄, SvmState.readU64_writeU64_same, hRollAdd, hRollPre, hSubNat]
  · rw [readU64_eq_of_mem_eq (fun _ _ => congrFun hlog_1 _), hm₈, skip64 (by omega) (by omega) (by omega),
      hm₇, skip64 (by omega) (by omega) (by omega), hm₆, skip64 (by omega) (by omega) (by omega),
      hm₅, SvmState.readU64_writeU64_same, hPendAdd, hPendPre]
  · rw [hA2 x hC, hm₂, mem_writeU64_outside_span _ _ _ _ (by omega) h72, hm₁]
    unfold SvmState.writeU8
    dsimp only
    rw [ite_eq_right fun h => h4 (eq_of_beq h)]
    exact hRateMem x hx
structure Op3Pre (L : RewardDbLayout) (c : AccountDb) (t : RewardDbTxn) (e : Pubkey) (u z : SvmState) : Prop where
  hl : 6 ≤ t.metas.length
  k0 : (t.metas[0]'(by omega)).key = L.cfgKey
  k1 : (t.metas[1]'(by omega)).key = e
  k3 : (t.metas[3]'(by omega)).key = L.targetEscrowKey
  k5 : (t.metas[5]'(by omega)).key = dbPubkey c L.cfgKey RewOff.targetTokProg
  nd : ∀ j : Nat, (hj : j < 6) → Nd c t j (by omega)
  w0 : metaIsWritable t.metas L.cfgKey = true
  w1 : metaIsWritable t.metas e = true
  sz0 : (dbData c L.cfgKey).size = 400
  sz1 : (dbData c e).size = 112
  zRoom : StackRoom z 465
  zHand : z.cpiHandler = defaultCpiHandler
  zPriv : z.callerSlotPrivileges = (t.serialize L c).callerSlotPrivileges
  zMem : SerOk L c t z
  mid : settleMid (UInt64.ofNat t.metas.length) (V t c 0) (V t c 1) (V t c 3) (V t c 4) (V t c 5) (V t c 2) z = .ok () u
theorem op3_pre {a e : Pubkey} {L : RewardDbLayout} {c d : AccountDb} {t : RewardDbTxn} {u : SvmState}
    (h : Run a L c d t 3) (ep : AtKey t 1 e) (ok : RewardModule.dispatch ACC_MEM_LO (t.serialize L c) = .ok () u) :
    ∃ z : SvmState, Op3Pre L c t e u z := by
  have ⟨inv, _, ho, hb, _⟩ := h
  obtain ⟨j⟩ := entry hb ho ok
  have hg := (compiled_settle_iff j).mp ok
  unfold handleSettleEpoch checkRewardCfg checkEpochAcc at hg
  simp only [bind_assoc] at hg
  svm_symexec hg
  cases j.parse.symm.trans hparse
  have hv := serializeTxWithCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId defaultCpiHandler hb.bounds
  have hm : j.n = UInt64.ofNat t.metas.length := by
    have h1 := (congrArg (fun x => x.1) (SvmStep.ok.inj (hv.parseIxOnly_valid.symm.trans j.parse)).1).symm
    rwa [txAccSpecs_length] at h1
  have hl : 6 ≤ t.metas.length := slot_len_ge hb j.parse (by decide) hreq
  cases (slot_nextCursor hb (by omega : 0 < t.metas.length)).symm.trans hcursor
  cases (slot_nextCursor hb (by omega : 1 < t.metas.length)).symm.trans hcursor_1
  cases (slot_nextCursor hb (by omega : 2 < t.metas.length)).symm.trans hcursor_2
  cases (slot_nextCursor hb (by omega : 3 < t.metas.length)).symm.trans hcursor_3
  cases (slot_nextCursor hb (by omega : 4 < t.metas.length)).symm.trans hcursor_4
  have hnd : ∀ idx : Nat, (hi : idx < 6) → Nd c t idx (by omega) := fun idx hi => match idx with
    | 0 => slot_nonDup hb _ hrequireNonDup | 1 => slot_nonDup hb _ hrequireNonDup_1
    | 2 => slot_nonDup hb _ hrequireNonDup_2 | 3 => slot_nonDup hb _ hrequireNonDup_3
    | 4 => slot_nonDup hb _ hrequireNonDup_4 | 5 => slot_nonDup hb _ hrequireNonDup_5
  have nd0 := hnd 0 (by decide)
  have nd1 := hnd 1 (by decide)
  have k0 := slot_AtKey (by omega) hb.cfg
  have k1 := slot_AtKey (by omega) ep
  have sz0 : (dbData c L.cfgKey).size = 400 := k0 ▸ slot_size_eq hb (by omega) nd0 hreq_4
  obtain ⟨_, z, hClk, hg⟩ := SymExec.step_bind hg
  obtain ⟨hZRoom, hZHand, hZPriv, hZMem⟩ := getSlot_room (n := 465) (by decide) hClk
  svm_symexec hg 2
  have hMid : settleMid (UInt64.ofNat t.metas.length) (V t c 0) (V t c 1) (V t c 3) (V t c 4)
      (V t c 5) (V t c 2) z = .ok () u := by
    rw [← hm]
    unfold settleMid
    simpa only [bind_assoc] using hg
  svm_symexec hg 6
  exact ⟨z, hl, k0, k1, (z_slot_key hb (by omega) (hnd 3 (by decide)) hZMem).symm.trans (hreq_14.trans
      ((k0 ▸ z_slot_pk (off := RewOff.targetEscrow) hb (by omega) nd0
        (fitSz (k0 ▸ sz0) (by decide)) (by decide) hZMem).trans inv.accounting.binding.targetKey)),
    (z_slot_key hb (by omega) (hnd 5 (by decide)) hZMem).symm.trans (hreq_16.trans (k0 ▸ z_slot_pk
      (off := RewOff.targetTokProg) hb (by omega) nd0 (fitSz (k0 ▸ sz0) (by decide)) (by decide) hZMem)),
    hnd, k0 ▸ slot_writable hb (by omega) nd0 hreq_1, k1 ▸ slot_writable hb (by omega) nd1 hreq_2, sz0,
    k1 ▸ slot_size_eq hb (by omega) nd1 hreq_7, hZRoom, hZHand, hZPriv, hZMem, hMid⟩
end Percolator.Verify.AbstractRewardDbOp3Tail
open Lean Elab Command in #eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardDbOp3Tail."
