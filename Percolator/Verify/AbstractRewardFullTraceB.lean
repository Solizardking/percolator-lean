import Percolator.Verify.AbstractRewardFullTraceA
namespace Percolator.Verify.AbstractRewardFullTrace
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.SvmPeel
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.DispatchFrameTactic LeanSVM.Verify.StructFrameAuto
open Percolator Percolator.RewardModule
/-- The entire start suffix preserves pending claims and frames all other account data. -/
theorem startEpochTail_framed {s t : SvmState} {cfg ep : AccountView}
    {terminal : Bool} {pulled : UInt64}
    (room : StackRoom s 57)
    (cfgValid : SpanValid cfg.dataPtr 400) (epValid : SpanValid ep.dataPtr 112)
    (separate : spansDisjoint cfg.dataPtr 400 ep.dataPtr 112)
    (run : startEpochTail cfg ep terminal pulled s = .ok () t) :
    MemStackOr s t (fun x => inSpan cfg.dataPtr 400 x ∨ inSpan ep.dataPtr 112 x) ∧
      t.readU64 (cfg.dataPtr + RewOff.pendingClaims) = s.readU64 (cfg.dataPtr + RewOff.pendingClaims) := by
  unfold startEpochTail at run
  svm_symexec run
  obtain ⟨cap, afterCap, capRun, run⟩ := SymExec.step_bind run
  obtain ⟨capFrame, capStack⟩ := maxEpochPot_frame (room.mono (by decide)) capRun
  have capRoom : StackRoom afterCap 49 := capStack.room_after room
  rcases (do_ite_ok_iff ..).mp run with ⟨_, run⟩ | ⟨_, run⟩
  all_goals
    obtain ⟨virt, afterVirt, virtRun, run⟩ := SymExec.step_bind run
    obtain ⟨virtFrame, virtStack⟩ : SymExec.SymFrame (fun _ => False) afterCap afterVirt ∧
        StackStep afterCap afterVirt 8 := by
      first
      | exact computeVirtBids_frame (capRoom.mono (by decide)) virtRun
      | (obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp virtRun
         exact ⟨SymExec.SymFrame.refl _ _, StackStep.refl _ _⟩)
    svm_symexec run
    obtain ⟨slot, afterClock, clockRun, run⟩ := SymExec.step_bind run
    obtain ⟨clockFrame, clockStack⟩ := getSlot_frame (virtStack.room_after capRoom) clockRun
    svm_symexec run 3
    have suffix := startEpochStores_frame cfgValid epValid run
    obtain ⟨_, _, _, _, pending⟩ := startEpochStores_accounting cfgValid epValid separate run
    exact ⟨by svm_pres_close, pending.trans (by svm_pres_close)⟩
def claimEntries (dex mkt auth mint vault dest tok : AccountView) : List MetaEntry :=
  [(dex, 1, 0), (mkt, 1, 0), (auth, 0, 1), (mint, 0, 0), (vault, 1, 0), (dest, 1, 0), (tok, 0, 0)]
def claimMarshal (buf : Ptr) (prog dex mkt auth mint vault dest tok : AccountView) (amount : UInt64) :
    SolanaM Unit := do
  storeU8 (buf + 544) 0 IxOp.claimReward
  storeU64 (buf + 544) 1 amount
  writeMetasList (buf + 40) (claimEntries dex mkt auth mint vault dest tok)
  writeInfosList (buf + 152) [dex, mkt, auth, mint, vault, dest, tok]
  writeInstruction buf prog.keyPtr (buf + 40) 7 (buf + 544) 9
def claimBody (prog dex mkt auth mint vault dest tok : AccountView) (amount : UInt64)
    (cfg : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 632
  claimMarshal buf prog dex mkt auth mint vault dest tok amount
  let groups ← writeRewPdaSeeds (buf + 560) cfg bump
  let rc ← sysInvokeSignedC buf (buf + 152) 7 groups 1
  SolanaM.require (rc == 0) rc
theorem bind_load64 {α : Type} (p off : Ptr) (f : UInt64 → SolanaM α) (s : SvmState) :
    (loadU64 p off >>= f) s = f (s.readU64 (p + off)) s := rfl
theorem claimBody_eq (prog : AccountView) (table : Ptr) (amount : UInt64) (cfg : Ptr) (bump : UInt8)
    (s : SvmState) :
    cpiClaimReward prog table amount cfg bump s =
      claimBody prog (s.readU64 (table + 0)) (s.readU64 (table + 8)) (s.readU64 (table + 16))
        (s.readU64 (table + 24)) (s.readU64 (table + 32)) (s.readU64 (table + 40))
        (s.readU64 (table + 48)) amount cfg bump s := by
  unfold cpiClaimReward
  rw [bind_load64, bind_load64, bind_load64, bind_load64, bind_load64, bind_load64, bind_load64]
  simp only [claimBody, claimMarshal, claimEntries, writeMetasList, writeInfosList,
    bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd, UInt64.add_zero]
/-- Caller account bytes that any of the decoded CPI views may write, including realloc space. -/
def rewardCpiRegion (s : SvmState) (views : List AccountView) (x : Ptr) : Prop :=
  ∃ a ∈ views, a.toNat ≤ x.toNat ∧
    x.toNat < a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat
/-- Account-region frame of a staged CPI wire behind a stack-only prefix, for any callee proposal. -/
private theorem rewardCpi_wire_frame {s₀ p s u t : SvmState} {call : CpiCallArgs} {k : Nat} {buf : Ptr}
    {program : AccountView} {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (bg : CpiScratchBudget s (UInt64.ofNat k) buf) (hk : k < 2 ^ 64)
    (scratch : CpiScratchFrame buf s.stackSp s u)
    (wire : CpiInvokeSpec s u call program ix entries views)
    (signed : SignedCpiCallSpec call u t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ views, WireAuto.CpiBufAuto.inAccMem a 88)
    (pre : MemStackOr p s (fun _ => False))
    (lengths : ∀ a ∈ views, p.readU64 (a + ABI.accDataLenOffset) = s₀.readU64 (a + ABI.accDataLenOffset))
    (limits : ∀ a ∈ views, a.dataPtr.toNat + (s₀.readU64 (a + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) :
    MemStackOr p t (rewardCpiRegion s₀ views) ∧ StackStep s t k ∧ t.slot = s.slot := by
  have hn := bg.bNat
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hk] at hn
  have frame : AccountFrameAuto.StepFrame (writableByte call u) k s t := by
    refine ⟨fun x hx => ?_, ?_, signed.frame.slotEq.trans scratch.slot⟩
    · have above : s.stackSp.toNat ≤ x.toNat := Nat.le_of_not_gt fun h => hx (Or.inl h)
      exact (signed.frame.mem x fun h => h.elim (fun h => by
        rw [scratch.sp] at h
        exact hx (Or.inl (by omega))) (fun h => hx (Or.inr h))).trans (wire.above x above)
    · have hs := signed.frame.stack
      unfold StackStep at hs ⊢
      rw [scratch.sp] at hs
      omega
  have len (a : AccountView) (ha : a ∈ views) :
      (s.readU64 (a + ABI.accDataLenOffset)).toNat = (s₀.readU64 (a + ABI.accDataLenOffset)).toNat := by
    have valid : SpanValid a 88 := mems a ha
    have field := valid.field_noWrap (off := ABI.accDataLenOffset) (w := 8) (by decide)
    refine congrArg UInt64.toNat ((readU64_eq_of_mem_agree field.2.1 fun x hx => pre x ?_).trans (lengths a ha))
    simp only [stackOrRegion, or_false]
    have := (mems a ha).1
    unfold inSpanNat at hx
    rw [field.1] at hx
    omega
  refine ⟨fun x outside => ?_, frame.stack, frame.slotEq⟩
  have xHi : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_gt fun h => outside (Or.inl h)
  have preserved := wire.preserve_account_span (p := x) (len := 1) frame hi
    (Nat.le_trans hi xHi) xHi mems fun a ha => Or.inr ⟨len a ha ▸ limits a ha, by
      have notIn : ¬ (a.toNat ≤ x.toNat ∧
          x.toNat < a.dataPtr.toNat + (s₀.readU64 (a + ABI.accDataLenOffset)).toNat +
            MAX_PERMITTED_DATA_INCREASE.toNat) := fun h => outside (Or.inr ⟨a, ha, h⟩)
      have := len a ha
      change x.toNat + 1 ≤ a.toNat ∨ _
      omega⟩
  exact (preserved x ⟨Nat.le_refl _, by
    change x.toNat < x.toNat + 1
    omega⟩).symm.trans (pre x fun h => h.elim (fun h => outside (Or.inl h)) False.elim)
/-- The outlined reward-claim CPI behind a stack-only prefix is framed by its seven decoded account views. -/
theorem cpiClaimReward_frame {prog dex mkt auth mint vault dest tok : AccountView} {table amount cfg : Ptr}
    {bump : UInt8} {p s t : SvmState}
    (room : StackRoom s 633)
    (mems : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok], WireAuto.CpiBufAuto.inAccMem a 88)
    (pre : MemStackOr p s (fun _ => False))
    (limits : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok],
      a.dataPtr.toNat + (p.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (tableEq : [s.readU64 (table + 0), s.readU64 (table + 8), s.readU64 (table + 16),
      s.readU64 (table + 24), s.readU64 (table + 32), s.readU64 (table + 40),
      s.readU64 (table + 48)] = [dex, mkt, auth, mint, vault, dest, tok])
    (run : cpiClaimReward prog table amount cfg bump s = .ok () t) :
    MemStackOr p t (rewardCpiRegion p [dex, mkt, auth, mint, vault, dest, tok]) ∧ StackStep s t 632 ∧
      t.slot = s.slot := by
  have run : claimBody prog dex mkt auth mint vault dest tok amount cfg bump s = .ok () t := by
    cases tableEq
    exact (claimBody_eq ..).symm.trans run
  let buf := s.stackSp - 632
  let L := metasFirstLayout buf (claimEntries dex mkt auth mint vault dest tok)
    [dex, mkt, auth, mint, vault, dest, tok] (buf + 560 + 56) 1
  obtain ⟨alloc, bg, _⟩ := CpiScratchBudget.alloc_frame (reserve := 632) (by decide)
    (room.mono (by decide)) (UInt64.lt_iff_toNat_lt.mpr room.1)
  have h7 : (7 : Nat) ≤ 255 := by decide
  have fits : L.Fits buf s.stackSp := bg.fits_metasFirst (by decide : 40 + 16 * 7 + 56 * 7 ≤ 632) h7 h7
  obtain ⟨s2, sM, sI, u, hOp, hM, hI, hX, wire, scratch, _, metas, infos, hdr, _, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 152) (kd := 544) prog IxOp.claimReward amount bg
      fits mems rfl rfl rfl (by decide)
      (by decide : 40 + 16 * 7 ≤ 544) (by decide : 152 + 56 * 7 ≤ 544)
      (by decide)
  have marshal : claimMarshal buf prog dex mkt auth mint vault dest tok amount
      { s with stackSp := buf } = .ok () u := by
    obtain ⟨_, v, h1, h2⟩ := (bind_ok_iff ..).mp hOp
    exact (bind_ok_iff ..).mpr ⟨(), v, h1, (bind_ok_iff ..).mpr ⟨(), s2, h2,
      (bind_ok_iff ..).mpr ⟨(), sM, hM, (bind_ok_iff ..).mpr ⟨(), sI, hI, hX⟩⟩⟩⟩
  unfold claimBody at run
  obtain ⟨b, v, ha, run⟩ := (bind_ok_iff ..).mp run
  cases alloc.symm.trans ha
  obtain ⟨_, actual, prep, run⟩ := (bind_ok_iff ..).mp run
  cases prep.symm.trans marshal
  obtain ⟨groups, z, seeds, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨groupsEq, sp, handler, caller, tx, slot, _, outside, _⟩ :=
    CpiStaging.writePdaSigner3_ok_spec (buf + 560) TAG_REW_AUTH cfg bump u z groups
      (Nat.le_of_lt (bg.lim (k := 560) (w := 72) (by decide))) seeds
  subst groups
  have ⟨trace, priv⟩ : z.cpiTrace = u.cpiTrace ∧ z.callerSlotPrivileges = u.callerSlotPrivileges := by
    cases seeds
    exact ⟨rfl, rfl⟩
  have scratchZ := scratch.stepSpan (bg.fit (k := 560) (w := 72) (by decide))
    sp handler caller tx slot trace priv outside
  have wireZ : CpiInvokeSpec s z L.call prog ⟨buf + 544, 9⟩ L.entries L.views :=
    CpiInvokeSpec.of_slices scratchZ
      (metas.preserve outside fun x hx => bg.disjNat (k1 := 40) (w1 := 112) (k2 := 560) (w2 := 72)
        (by decide) (by decide) (Or.inl (by decide)) (by simpa [L, metasFirstLayout, claimEntries] using hx))
      (infos.preserve outside fun x hx => bg.disjNat (k1 := 152) (w1 := 392) (k2 := 560) (w2 := 72)
        (by decide) (by decide) (Or.inl (by decide)) (by simpa [L, metasFirstLayout, claimEntries] using hx))
      (hdr.preserve outside fun x hx =>
        bg.disjNat (k1 := 0) (w1 := 40) (k2 := 560) (w2 := 72) (by decide) (by decide)
          (Or.inl (by decide)) ((u64_add_0 buf).symm ▸ hx))
  exact rewardCpi_wire_frame (k := 632) bg (by decide) scratchZ wireZ (signedCall_of_checked run) room.2 mems
    pre (fun _ _ => rfl) limits
def bidTransferEntries (src mint dst auth : AccountView) : List MetaEntry :=
  [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)]
def bidTransferMarshal (buf : Ptr) (tok src mint dst auth : AccountView)
    (amount : UInt64) (decimals : UInt8) : SolanaM Unit := do
  storeU8 (buf + 328) 0 12
  storeU64 (buf + 328) 1 amount
  storeU8 (buf + 328) 9 decimals
  writeMetasList (buf + 40) (bidTransferEntries src mint dst auth)
  writeInfosList (buf + 104) [src, mint, dst, auth]
  writeInstruction buf tok.keyPtr (buf + 40) 4 (buf + 328) 10
def bidTransferBody (tok src mint dst auth : AccountView) (amount : UInt64) (decimals : UInt8) :
    SolanaM Unit := do
  let buf ← stackAlloc 344
  bidTransferMarshal buf tok src mint dst auth amount decimals
  let rc ← sysInvokeSignedC buf (buf + 104) 4 0 0
  SolanaM.require (rc == 0) rc
theorem mirrorBidTransfer_eq (tok : AccountView) (table : Ptr) (amount : UInt64) (decimals : UInt8)
    (s : SvmState) :
    SplTokenSpecs.mirrorExecTransferChecked tok table amount decimals 0 s =
      bidTransferBody tok (s.readU64 (table + 0)) (s.readU64 (table + 8))
        (s.readU64 (table + 16)) (s.readU64 (table + 24)) amount decimals s := by
  unfold SplTokenSpecs.mirrorExecTransferChecked
  rw [bind_load64, bind_load64, bind_load64, bind_load64]
  simp only [bidTransferBody, bidTransferMarshal, bidTransferEntries, writeMetasList, writeInfosList,
    bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd, UInt64.add_zero, beq_self_eq_true,
    ↓reduceIte]
/-- Transfer framing uses the compiled unsigned wire, including Token-2022 transfers with fees. -/
theorem bidTransfer_frame {s₀ s t : SvmState} {tok src mint dst auth : AccountView}
    {amount : UInt64} {decimals : UInt8}
    (room : StackRoom s 377)
    (mems : ∀ a ∈ [src, mint, dst, auth], WireAuto.CpiBufAuto.inAccMem a 88)
    (lengths : ∀ a ∈ [src, mint, dst, auth],
      s.readU64 (a + ABI.accDataLenOffset) = s₀.readU64 (a + ABI.accDataLenOffset))
    (limits : ∀ a ∈ [src, mint, dst, auth],
      a.dataPtr.toNat + (s₀.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (run : tokenTransferChecked tok src mint dst auth amount decimals s = .ok () t) :
    MemStackOr s t (rewardCpiRegion s₀ [src, mint, dst, auth]) := by
  unfold tokenTransferChecked at run
  svm_symexec run 5
  change SplTokenSpecs.mirrorExecTransferChecked tok accs4 amount decimals 0 s₅ = .ok () t at run
  rw [mirrorBidTransfer_eq,
    show s₅.readU64 (accs4 + 0) = src by svm_pres_close,
    show s₅.readU64 (accs4 + 8) = mint by svm_pres_close,
    show s₅.readU64 (accs4 + 16) = dst by svm_pres_close,
    show s₅.readU64 (accs4 + 24) = auth by svm_pres_close] at run
  have scratch : MemStackOr s s₅ (fun _ => False) := by svm_pres_close
  have room5 : StackRoom s₅ 345 := (by svm_pres_close : StackStep s s₅ 32).room_after room
  let buf := s₅.stackSp - 344
  let L := metasFirstLayout buf (bidTransferEntries src mint dst auth) [src, mint, dst, auth] 0 0
  obtain ⟨alloc, bg, sc0⟩ := CpiScratchBudget.alloc_frame (reserve := 344) (by decide)
    (room5.mono (by decide)) (UInt64.lt_iff_toNat_lt.mpr room5.1)
  have fits : L.Fits buf s₅.stackSp := bg.fits_metasFirst (by decide : 40 + 16 * 4 + 56 * 4 ≤ 344)
    (by decide : 4 ≤ 255) (by decide : 4 ≤ 255)
  unfold bidTransferBody at run
  obtain ⟨b, v, ha, run⟩ := (bind_ok_iff ..).mp run
  cases alloc.symm.trans ha
  obtain ⟨_, u, marshal, run⟩ := (bind_ok_iff ..).mp run
  unfold bidTransferMarshal at marshal
  obtain ⟨_, s1, op, marshal⟩ := (bind_ok_iff ..).mp marshal
  obtain ⟨_, s2, amt, marshal⟩ := (bind_ok_iff ..).mp marshal
  obtain ⟨_, s3, dec, marshal⟩ := (bind_ok_iff ..).mp marshal
  have sc1 := sc0.step_storeU8 ((u64_add_0 (buf + 328)).symm ▸ bg.fit (k := 328) (w := 1) (by decide)) op
  have sc2 := sc1.step_storeU64
    ((UInt64.add_assoc buf 328 1).symm ▸ bg.fit (k := 329) (w := 8) (by decide)) amt
  have sc3 := sc2.step_storeU8
    ((UInt64.add_assoc buf 328 9).symm ▸ bg.fit (k := 337) (w := 1) (by decide)) dec
  have wire := marshalLayout_spec (order := .metasFirst) (program := tok)
    (ix := ⟨buf + 328, 10⟩) fits sc3 (Nat.le_refl _)
    (fun a ha => AccWindow.of_inAccMem88 (mems a ha)) marshal
  exact (rewardCpi_wire_frame (k := 344) bg (by decide) wire.2 wire.1 (signedCall_of_checked run) room5.2 mems
    scratch lengths limits).1
end Percolator.Verify.AbstractRewardFullTrace
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardFullTrace."
