import Percolator.Verify.AbstractRewardDbSlots
/-! `startSkip`: under `defaultCpiHandler`, `op1` skips the optional DEX reward-pull CPI into `startEpochTail`. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractRewardDbStartSkip
open LeanSVM Input Verify MathSpecs CPI DoStep TxForward SvmPeel CpiInvokeAuto AccountView Percolator RewardModule
open AbstractRewardAccountDb AbstractRewardAccountReadback AbstractRewardAccountTrace AbstractRewardAccountComplete
open AbstractRewardTraceInv TypedRewardCompiledTrace AbstractRewardFullTrace AbstractRewardDbWorld
open AbstractRewardDbLocal AbstractRewardDbSlots
theorem noPull (m : UInt64 → UInt8) (i : CpiInvocation) (tag : m i.dataPtr = IxOp.claimReward) :
    defaultCpiHandler m i = (1, m) := by
  have lo : (memReadU32 m i.dataPtr).toUInt8 = IxOp.claimReward := (u32_byte0 _ _ _ _).trans tag
  have no (n : UInt32) (h : n.toUInt8 ≠ IxOp.claimReward) : (memReadU32 m i.dataPtr == n) = false :=
    beq_false_of_ne fun eq => h ((congrArg UInt32.toUInt8 eq.symm).trans lo)
  unfold defaultCpiHandler
  cases resolveDefaultCpiInfos m i with
  | none => rfl
  | some _ =>
    extract_lets _ _ _ _ _ _ _ _ _ opSys _ _ opSpl
    have h2 : (opSys == 2) = false := no 2 (by decide)
    have h8 : (opSys == 8) = false := no 8 (by decide)
    have h1 : (opSys == 1) = false := no 1 (by decide)
    change opSpl = IxOp.claimReward at tag
    simp -zeta [h2, h8, h1, tag, IxOp.claimReward]
theorem marshalTag {prog dex mkt auth mint vault dest tok : AccountView} {amount : UInt64} {s : SvmState}
    (room : StackRoom s 633)
    (mems : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok], WireAuto.CpiBufAuto.inAccMem a 88) :
    let b := s.stackSp - 632
    ∃ z, claimMarshal b prog dex mkt auth mint vault dest tok amount { s with stackSp := b } = .ok () z ∧
    z.cpiHandler = s.cpiHandler ∧ IxHdrReady z b prog.keyPtr (b + 40) 7 (b + 544) 9 ∧
    z.mem (b + 544) = IxOp.claimReward := by
  let buf := s.stackSp - 632
  let L := metasFirstLayout buf (claimEntries dex mkt auth mint vault dest tok)
    [dex, mkt, auth, mint, vault, dest, tok] (buf + 560 + 56) 1
  have bg : CpiScratchBudget s 632 buf := ⟨room.mono (by decide), UInt64.lt_iff_toNat_lt.mpr room.1, rfl⟩
  have fits : L.Fits buf s.stackSp := bg.fits_metasFirst (by decide : 40 + 16 * 7 + 56 * 7 ≤ 632)
    (by decide : (7 : Nat) ≤ 255) (by decide : (7 : Nat) ≤ 255)
  obtain ⟨s2, sM, sI, u, hOp, hM, hI, hX, wire, _, _, _, _, hdr, bytes, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 152) (kd := 544) prog IxOp.claimReward
      amount bg fits mems rfl rfl rfl (by decide) (by decide : 40 + 16 * 7 ≤ 544)
      (by decide : 152 + 56 * 7 ≤ 544) (by decide)
  obtain ⟨_, v, h1, h2⟩ := (bind_ok_iff ..).mp hOp
  exact ⟨u, (bind_ok_iff ..).mpr ⟨(), v, h1, (bind_ok_iff ..).mpr ⟨(), s2, h2,
    (bind_ok_iff ..).mpr ⟨(), sM, hM, (bind_ok_iff ..).mpr ⟨(), sI, hI, hX⟩⟩⟩⟩,
    wire.handler, hdr, (List.cons.inj bytes.2).1⟩
theorem bodyReject {prog dex mkt auth mint vault dest tok : AccountView} {amount : UInt64} {cfg : Ptr}
    {bump : UInt8} {s t : SvmState} (room : StackRoom s 633)
    (mems : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok], WireAuto.CpiBufAuto.inAccMem a 88)
    (hd : s.cpiHandler = defaultCpiHandler)
    (run : claimBody prog dex mkt auth mint vault dest tok amount cfg bump s = .ok () t) : False := by
  let buf := s.stackSp - 632
  let L := metasFirstLayout buf (claimEntries dex mkt auth mint vault dest tok)
    [dex, mkt, auth, mint, vault, dest, tok] (buf + 560 + 56) 1
  have bg : CpiScratchBudget s 632 buf := ⟨room.mono (by decide), UInt64.lt_iff_toNat_lt.mpr room.1, rfl⟩
  obtain ⟨u, marshal, hand, dp, bt⟩ := marshalTag (prog := prog) (amount := amount) room mems
  unfold claimBody at run
  obtain ⟨b, _, alloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hb, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  rw [show (((632 : UInt64) + 7) &&& 0xfffffffffffffff8) = 632 by decide] at hb
  subst b
  obtain ⟨_, _, prep, run⟩ := (bind_ok_iff ..).mp run
  cases prep.symm.trans marshal
  obtain ⟨groups, z, seeds, run⟩ := (bind_ok_iff ..).mp run
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have hSpHi := room.2
  have := bg.bNat
  have := room.1
  have hC : (632 : UInt64).toNat = 632 ∧ (40 : UInt64).toNat = 40 ∧ (72 : UInt64).toNat = 72 := by decide
  have hB0 : buf.toNat + 632 = s.stackSp.toNat := by omega
  have h560 := addConst (p := buf) (c := 560) (n := 560) rfl (by omega)
  have h544 := addConst (p := buf) (c := 544) (n := 544) rfl (by omega)
  have fitBuf := bg.fit0 (by decide : 632 ≤ 632)
  obtain ⟨_, _, handler, _, _, _, _, outside, _⟩ :=
    CpiStaging.writePdaSigner3_ok_spec (buf + 560) TAG_REW_AUTH cfg bump u z groups (by omega) seeds
  subst groups
  have signed : SignedCpiCallSpec L.call z t := signedCall_of_checked run
  have tag : z.mem (L.call.inv z).dataPtr = IxOp.claimReward := by
    change z.mem (z.readU64 (buf + 24)) = _
    have d := dp.preserve outside fun x hx => by
      change inSpanNat buf 40 x at hx
      unfold inSpanNat at hx ⊢
      omega
    rw [d.2.2.2.2.1]
    exact (outside _ fun hIn => by
      unfold inSpanNat at hIn
      change (buf + 560).toNat ≤ (buf + 544).toNat ∧ _ at hIn
      omega).trans bt
  have ok := signed.success
  rw [handler, hand, hd, noPull _ _ tag] at ok
  cases ok
theorem prefixKeep {s t : SvmState} {cfg : AccountView} (j : DispatchAt ACC_MEM_LO s cfg 1) (_room : StackRoom s 745)
    (run : RewardModule.dispatch ACC_MEM_LO s = .ok () t) :
    ∃ (ep dex mkt auth mint vault dest tok prog : AccountView) (z : SvmState) (pulled : UInt64) (terminal : Bool),
    nextCursor cfg s = .ok ep s ∧ nextCursor ep s = .ok dex s ∧ nextCursor dex s = .ok mkt s ∧
    nextCursor mkt s = .ok auth s ∧ nextCursor auth s = .ok mint s ∧ nextCursor mint s = .ok vault s ∧
    nextCursor vault s = .ok dest s ∧ nextCursor dest s = .ok tok s ∧ nextCursor tok s = .ok prog s ∧
    (∀ v ∈ [dex, mkt, auth, mint, vault, dest, tok], RewardModule.requireNonDup v s = .ok () s) ∧
    10 ≤ j.n ∧ startEpochTail cfg ep terminal pulled z = .ok () t ∧ ((z = s ∧ pulled = 0) ∨
    ∃ (prep : SvmState) (table amount : UInt64) (bump : UInt8), prep.cpiHandler = s.cpiHandler ∧ StackStep s prep 56 ∧
    [prep.readU64 (table + 0), prep.readU64 (table + 8), prep.readU64 (table + 16), prep.readU64 (table + 24),
    prep.readU64 (table + 32), prep.readU64 (table + 40), prep.readU64 (table + 48)] =
    [dex, mkt, auth, mint, vault, dest, tok] ∧ cpiClaimReward prog table amount cfg.keyPtr bump prep = .ok () z ∧
    (splBalance z dest).toNat = (splBalance s dest).toNat + pulled.toNat) := by
  have h := (compiled_start_iff j).mp run
  unfold handleStartEpoch checkRewardCfg at h
  simp only [bind_assoc] at h
  svm_symexec h
  cases j.parse.symm.trans hparse
  have nd : ∀ v ∈ [dex, mkt, rewAuthPda, quoteMint, dexVault, quoteVault, quoteTokProg],
      RewardModule.requireNonDup v s = .ok () s := fun v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals assumption
  rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
  · svm_symexec h
    rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
    · svm_symexec h
      rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
      · svm_symexec h 10
        obtain ⟨_, z, claim, h⟩ := SymExec.step_bind h
        svm_symexec h 2
        refine ⟨_, _, _, _, _, _, _, _, _, z, _, _, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5,
          hcursor_6, hcursor_7, hcursor_8, nd, hreq, h,
          Or.inr ⟨_, _, _, _, ?_, (by svm_pres_close), ?_, claim, ?_⟩⟩
        · subst_vars
          rfl
        · congr 1
          all_goals svm_pres_close
        have := u64_sub_toNat_noWrap hsub
        change (z.readU64 (dataPtr quoteVault + 64)).toNat = (s.readU64 (dataPtr quoteVault + 64)).toNat +
          (z.readU64 (dataPtr quoteVault + 64) - s.readU64 (dataPtr quoteVault + 64)).toNat
        omega
      · exact ⟨_, _, _, _, _, _, _, _, _, s, 0, _, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5,
          hcursor_6, hcursor_7, hcursor_8, nd, hreq, h, Or.inl ⟨rfl, rfl⟩⟩
    · svm_symexec h
      exact ⟨_, _, _, _, _, _, _, _, _, s, 0, _, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5,
        hcursor_6, hcursor_7, hcursor_8, nd, hreq, h, Or.inl ⟨rfl, rfl⟩⟩
  · svm_symexec h
    exact ⟨_, _, _, _, _, _, _, _, _, s, 0, _, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5,
      hcursor_6, hcursor_7, hcursor_8, nd, hreq, h, Or.inl ⟨rfl, rfl⟩⟩
theorem startSkip {L : RewardDbLayout} {c : AccountDb} {t : RewardDbTxn} {u : SvmState} (hb : t.Bound L c)
    (ho : byteArrayRead t.ix 0 = 1) (ok : RewardModule.dispatch ACC_MEM_LO (t.serialize L c) = .ok () u) :
    ∃ term, startEpochTail (V t c 0) (V t c 1) term 0 (t.serialize L c) = .ok () u := by
  obtain ⟨j⟩ := entry hb ho ok
  have room : StackRoom (t.serialize L c) 745 := stackRoom_ser (by decide)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, term, c1, c2, c3, c4, c5, c6, c7, c8, _, nd, len, tail, branch⟩ :=
    prefixKeep j room ok
  have hl : 10 ≤ t.metas.length := slot_len_ge hb j.parse (by decide) len
  cases (slot_nextCursor hb (by omega : 0 < t.metas.length)).symm.trans c1
  cases (slot_nextCursor hb (by omega : 1 < t.metas.length)).symm.trans c2
  cases (slot_nextCursor hb (by omega : 2 < t.metas.length)).symm.trans c3
  cases (slot_nextCursor hb (by omega : 3 < t.metas.length)).symm.trans c4
  cases (slot_nextCursor hb (by omega : 4 < t.metas.length)).symm.trans c5
  cases (slot_nextCursor hb (by omega : 5 < t.metas.length)).symm.trans c6
  cases (slot_nextCursor hb (by omega : 6 < t.metas.length)).symm.trans c7
  cases (slot_nextCursor hb (by omega : 7 < t.metas.length)).symm.trans c8
  rcases branch with ⟨rfl, rfl⟩ | ⟨z, tab, amt, bump, hd, st, eq, call, _⟩
  · exact ⟨_, tail⟩
  · exfalso
    rw [claimBody_eq] at call
    apply bodyReject (s := z) (st.room_after (room.mono (by decide))) _ hd call
    rw [eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro v (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals exact marker hb (by omega) (nd _ (by simp))
end Percolator.Verify.AbstractRewardDbStartSkip
open Lean Elab Command in #eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardDbStartSkip."
