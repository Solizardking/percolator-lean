/-
  Percolator.Verify.PromiseCompanionFootprintsC
  Compiled owner-scoped write footprint of `OracleAmmMatcher` (#176), on the kit of `PromiseCompanionFootprintsA`.
  PROVED here, for ALL four opcodes of the compiled `OracleAmmMatcher.dispatch` (0 `InitOracleAmm`, 2 `OracleAmmQuote`,
  3 `RequestAmmExit`, 4 `CancelAmmExit`. Any other opcode never succeeds):
  * `oracleAmm_dispatch_foot`: a successful dispatch on a valid serialized input, ASSUMING at least 2,048 bytes
    of stack room (`2048 ≤ s.stackSp.toNat`), changes at or above the stack pointer only data bytes of real
    non-duplicate slots whose owner field is the matcher's own program id. Bytes BELOW the entry stack pointer
    (the matcher's own frames) are exempt: nothing is claimed about them.
  * `oracleAmm_dispatch_foreign_kept` / `oracleAmm_exec_foreign_kept`: through `commitTx` and
    `executeChainTxnWithCpi`, every pre-existing account owned by ANY other program is equal before and after.
    Both assume `AgaveTxBounds` (at most 255 accounts, no wrap of an account stride or of the input buffer) and
    `CpiPolicyAgave progId hCpi`: `TxPreserves` requires the policy too, although `HandlerFoot.kept` does not use
    it. The stack-room assumption is discharged there (`2048 ≤ STACK_MEM_HI`).
  `OracleAmmMatcher` performs no CPI. For a run as a CPI callee only `oracleAmm_dispatch_foot` applies. Kit
  additions: 16/32-bit store and `pubkeyCopy` rules. NOT proved: CPI companions.
-/
import Percolator.Verify.TypedOracleAmmSpecs
import Percolator.Verify.PromiseCompanionFootprintsA

namespace Percolator.Verify.PromiseCompanionFootprintsC

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DispatchWaveAuto
open Percolator.OracleAdapter Percolator.OracleAmmMatcher Percolator.Verify.PromiseCompanionFootprintsA

/-! ### More structural rules -/
theorem store16_Foot {W : Ptr → Prop} {p o : UInt64} {v : UInt16} (sub : ∀ x, WSpan (p + o) 2 x → W x) :
    Foot W 0 (storeU16 p o v) :=
  fun s r t _ e => by
    svm_symexec e
    exact ⟨hframe.weaken sub, hstack⟩
theorem store32_Foot {W : Ptr → Prop} {p o : UInt64} {v : UInt32} (sub : ∀ x, WSpan (p + o) 4 x → W x) :
    Foot W 0 (storeU32 p o v) :=
  fun s r t _ e => by
    svm_symexec e
    exact ⟨hframe.weaken sub, hstack⟩
theorem pkCopy_Foot {W : Ptr → Prop} {d q : Ptr} (sub : ∀ x, WSpan d 32 x → W x) : Foot W 0 (pubkeyCopy d q) :=
  fun _ _ _ _ e =>
  ⟨(SymFrame.of_pubkeyCopy e).weaken sub, PeelFrameAuto.pubkeyCopy_stackStep 0 e⟩

theorem clockTs_foot {r : UInt64 × UInt64} {s t : SvmState} (hr : 40 ≤ s.stackSp.toNat)
    (h : getClockSlotAndTs s = .ok r t) : SymFrame (fun _ => False) s t ∧ StackStep s t 40 := by
  unfold getClockSlotAndTs at h
  svm_symexec +split h
  refine ⟨hframe.weaken_below fun x hx => Or.inl ?_, hstack⟩
  have := x.toNat_lt
  unfold WSpan at hx
  omega

theorem sha_frame {v n o rc : UInt64} {s t : SvmState} (nw : o.toNat + 32 ≤ 2 ^ 64)
    (e : sysSha256 v n o s = .ok rc t) : SymFrame (WSpan o 32) s t ∧ StackStep s t 0 := by
  unfold sysSha256 at e
  split at e
  · cases e
  · cases e
    refine ⟨⟨fun x hx => ?_, Nat.le_refl _, rfl⟩, StackStep.refl _ _⟩
    have len := Sha256.hash_length (s.readSliceVec v n.toNat)
    refine SvmState.writeBytes_mem_outside s o _ x (len ▸ nw) ?_
    simp only [WSpan, not_or, len] at hx ⊢
    omega
theorem verify_foot {a : AccountView} {m : Ptr} {s t : SvmState} (hr : 144 ≤ s.stackSp.toNat)
    (h : verifyOracleAdapterPda a m s = .ok () t) : SymFrame (fun _ => False) s t ∧ StackStep s t 144 := by
  unfold verifyOracleAdapterPda at h
  svm_symexec +split h
  obtain ⟨rc, s', e₁, e₂⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have := s.stackSp.toNat_lt
  have ⟨f, st⟩ := sha_frame (o := buf + 112) (by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat]
    omega) e₁
  svm_symexec e₂
  subst hpost
  have st' := hstack.trans st
  refine ⟨(hframe.trans f).weaken_below fun x hx => Or.inl ?_, st'⟩
  have := x.toNat_lt
  revert hx
  repeat' with_reducible refine or_imp.mpr ⟨?_, ?_⟩
  all_goals
    intro hx
    simp only [WSpan, UInt64.toNat_add, UInt64.toNat_ofNat] at hx
    omega

theorem slot_rec {d i c x : Ptr} {k : Nat} (hi : i.toNat < 8) (le : c.toNat + k ≤ 184)
    (h : WSpan (d + AmmOff.slotsBase + i * AmmOff.slotStride + c) k x) : Rec d 1856 x := by
  have e : d + AmmOff.slotsBase + i * AmmOff.slotStride + c = d + (AmmOff.slotsBase + i * AmmOff.slotStride + c) := by
    simp only [UInt64.add_assoc]
  have n : (AmmOff.slotsBase + i * AmmOff.slotStride + c).toNat = 384 + 184 * i.toNat + c.toNat := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, AmmOff.slotsBase, AmmOff.slotStride, UInt64.toNat_ofNat]
    omega
  exact off_rec (by omega) (e ▸ h)
theorem mkt_rec {d i x : Ptr} (hi : i.toNat < 8) (h : WSpan (d + (AmmOff.allowedMarkets + i * 8)) 8 x) :
    Rec d 1856 x :=
  off_rec (by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, AmmOff.allowedMarkets, UInt64.toNat_ofNat]
    omega) h
macro_rules | `(tactic| rec_span) => `(tactic| first
  | (with_reducible refine slot_rec (by assumption) ?_
     decide)
  | with_reducible exact mkt_rec (by assumption))

section Kernels
variable {W : Ptr → Prop} {d : Ptr}
theorem ofPure {α : Type} {m : SolanaM α} (hp : PureM m) : Foot W 0 m := @Foot.pureOp _ _ m ⟨hp⟩
theorem rewards_Foot {a f e c : UInt64} : Foot (Rec d 1856) 8 (updateAmmRewardCounters d a f e c) := by
  unfold updateAmmRewardCounters
  apply Foot.relax
  case h => foot_go
  case le => decide
theorem persist_Foot {i dc a v : UInt64} {sd : UInt8} (hi : i.toNat < 8) :
    Foot (Rec d 1856) 0 (persistAmmInvLegacy (d + AmmOff.slotsBase + i * AmmOff.slotStride) dc a v sd) := by
  unfold persistAmmInvLegacy
  apply Foot.relax
  case h => foot_go
  case le => decide
theorem imCap_Foot {a b c e f g : UInt64} : Foot W 16 (requireAmmImEntryCap a b c e f g) := by
  unfold requireAmmImEntryCap
  apply Foot.relax
  case h => foot_go
  case le => decide
theorem sumCorr_Foot {f : Ptr} {m n : UInt64} {g sd : UInt8} (i acc : UInt64) :
    Foot W 0 (sumCorrGroupMmSideLoop d f m n g sd i acc) := by
  induction i, acc using sumCorrGroupMmSideLoop.induct d f m n g sd
  case case3 i acc hi =>
    rw [sumCorrGroupMmSideLoop]
    simp only [hi, ↓reduceDIte]
    exact Foot.pureOp _
  all_goals
    rename_i hi _ ih
    rw [sumCorrGroupMmSideLoop]
    simp only [hi, ↓reduceDIte]
    apply Foot.relax
    case h => foot_go [ofPure (TypedOracleAmmSpecs.pure_findPflLegSlotLoop _ _ _), ih _]
    case le => decide
theorem noDup_Foot {m n : UInt64} (j : UInt64) : Foot W 0 (checkNoDupMarketLoop d m j n) := by
  induction j using checkNoDupMarketLoop.induct n with
  | case1 j hj ih =>
    rw [checkNoDupMarketLoop]
    simp only [hj, ↓reduceDIte]
    apply Foot.relax
    case h => foot_go [ih]
    case le => decide
  | case2 j hj =>
    rw [checkNoDupMarketLoop]
    simp only [hj, ↓reduceDIte]
    exact Foot.pureOp _
theorem feed_Foot {a : AccountView} {k o f : Ptr} {ft : UInt8} {pin st : Bool} {age sl ts : UInt64} :
    Foot W 0 (parseOracleFeed a k o f ft pin st age sl ts) := by
  unfold parseOracleFeed scaleU128ToE6 scaleU64ToE6Ceil scaleU64ToE6 divU128By64Ceil divU128By64
  apply Foot.relax
  case h => foot_go
  case le => decide
theorem ofStack {α : Type} {m : SolanaM α} {k : Nat} (h : ∀ {s r t}, k ≤ s.stackSp.toNat → m s = .ok r t →
    SymFrame (fun _ => False) s t ∧ StackStep s t k) : Foot W k m := fun _ _ _ hr e =>
  have ⟨f, st⟩ := h hr e
  ⟨f.weaken fun _ => False.elim, st⟩
theorem clock_Foot : Foot W 40 getClockSlotAndTs := ofStack clockTs_foot
theorem verify_Foot {a : AccountView} {m : Ptr} : Foot W 144 (verifyOracleAdapterPda a m) := ofStack verify_foot
theorem body_Foot {f : Ptr} {fa : AccountView} {rs mid mq mp mm ms na : UInt64} {mo tl ir : UInt8}
    (hi : ms.toNat < 8) : Foot (Rec d 1856) 512
      (oracleAmmQuoteBody d (d + AmmOff.slotsBase + ms * AmmOff.slotStride) f fa rs mid mq mp mm ms na mo tl ir) := by
  unfold oracleAmmQuoteBody requireAmmExitOpen
  apply Foot.relax
  case h =>
    foot_go [ofPure (TypedOracleAmmSpecs.pure_findPflLegSlotLoop _ _ _), clock_Foot, feed_Foot, imCap_Foot,
      store32_Foot (fun x => by rec_close), sumCorr_Foot _ _, rewards_Foot, persist_Foot hi]
  case le => decide
theorem seed_Foot {a p : AccountView} : Foot (Rec d 1856) 0 (seedAmmMinEquity d a p) := by
  unfold seedAmmMinEquity
  apply Foot.relax
  case h => foot_go
  case le => decide
theorem initLoop_Foot {ix pk : Ptr} {n : UInt64} (hn : n.toNat ≤ 8) (a : AccountView) (i : UInt64) :
    Foot (Rec d 1856) (144 * (n.toNat - i.toNat)) (initAmmMarketsLoop d ix pk a i n) := by
  induction a, i using initAmmMarketsLoop.induct n with
  | case1 a i hi ih =>
    have lt := UInt64.lt_iff_toNat_lt.mp hi
    have i8 : i.toNat < 8 := by omega
    rw [initAmmMarketsLoop]
    simp only [hi, ↓reduceDIte]
    apply Foot.relax
    case h =>
      foot_go [ih _, verify_Foot, noDup_Foot _, store16_Foot (fun x => by rec_close),
        store32_Foot (fun x => by rec_close), pkCopy_Foot (fun x => by rec_close)]
    case le =>
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.zero_add, Nat.max_self] at lt ⊢
      omega
  | case2 a i hi =>
    rw [initAmmMarketsLoop]
    simp only [hi, ↓reduceDIte]
    exact (Foot.pureOp _).relax (Nat.zero_le _)
end Kernels

theorem reqExit_foot : HandlerFoot 40 handleRequestAmmExit := by
  intro input accs ixLen s t hv hr h
  unfold handleRequestAmmExit checkAmmExitAuth at h
  svm_symexec +split h using [getClockSlot_foot]
  all_goals own_done 1856 slot3 hv hparse
theorem cancelExit_foot : HandlerFoot 40 handleCancelAmmExit := by
  intro input accs ixLen s t hv hr h
  unfold handleCancelAmmExit checkAmmExitAuth at h
  svm_symexec +split h using [getClockSlot_foot]
  all_goals own_done 1856 slot3 hv hparse
theorem findMkt_foot {d m i c r : UInt64} {s t : SvmState} (h : findAmmMarketSlotLoop d m i c s = .ok r t) :
    SymFrame (fun _ => False) s t ∧ StackStep s t 0 :=
  ofPure (TypedOracleAmmSpecs.pure_findAmmMarketSlotLoop d m i c) s r t (Nat.zero_le _) h
theorem body_foot {d f : Ptr} {fa : AccountView} {rs mid mq mp mm ms na : UInt64} {mo tl ir : UInt8} {s t : SvmState}
    (hi : ms < na) (hn : na ≥ 1 ∧ na ≤ MAX_LEGS) (hr : 512 ≤ s.stackSp.toNat)
    (h : oracleAmmQuoteBody d (d + AmmOff.slotsBase + ms * AmmOff.slotStride) f fa rs mid mq mp mm ms na mo tl ir s =
      .ok () t) : SymFrame (Rec d 1856) s t ∧ StackStep s t 512 :=
  body_Foot (by
    have := UInt64.lt_iff_toNat_lt.mp hi
    have := UInt64.le_iff_toNat_le.mp hn.2
    simp only [MAX_LEGS, UInt64.toNat_ofNat] at this
    omega) s () t hr h
theorem quote_foot : HandlerFoot 512 handleOracleAmmQuote := by
  intro input accs ixLen s t hv hr h
  unfold handleOracleAmmQuote at h
  svm_symexec +split h using [findMkt_foot, body_foot]
  all_goals own_done 1856 slot3 hv hparse
theorem seed_foot {d : Ptr} {a p : AccountView} {s t : SvmState} (h : seedAmmMinEquity d a p s = .ok () t) :
    SymFrame (Rec d 1856) s t ∧ StackStep s t 0 :=
  seed_Foot s () t (Nat.zero_le _) h
theorem initLoop_foot {d ix pk : Ptr} {a : AccountView} {n : UInt64} {pa : UInt8} {s t : SvmState}
    (hn : (pa ≤ 1 ∧ n ≥ 1) ∧ n ≤ MAX_LEGS) (hr : 1152 ≤ s.stackSp.toNat)
    (h : initAmmMarketsLoop d ix pk a 0 n s = .ok () t) : SymFrame (Rec d 1856) s t ∧ StackStep s t 1152 := by
  have le := UInt64.le_iff_toNat_le.mp hn.2
  simp only [MAX_LEGS, UInt64.toNat_ofNat] at le
  exact ((initLoop_Foot le a 0).relax (by
    simp only [UInt64.toNat_ofNat]
    omega)) s () t hr h
/-- Slot 0 of an input parsed by `parseIxOnly`, once the handler checked the count and the non-duplicate marker. -/
theorem slotIx {input : Ptr} {accs : List SerializedAccSpec} {ixLen n : UInt64} {a0 pid : Ptr}
    {ix : LeanSVM.ByteSlice} {s s' : SvmState} (hv : ValidSerializedInput s input accs ixLen)
    (h : parseIxOnly input s = .ok (n, a0, ix, pid) s') (hn : n ≥ 6) (m0 : s.readU8 a0 = ABI.nonDupMarker) :
    Slot0 input accs ixLen a0 pid := by
  rw [hv.parseIxOnly_valid] at h
  cases h
  have hk : 0 < accs.length := Nat.pos_of_ne_zero fun e => absurd (e ▸ hn) (by decide)
  exact ⟨hk, rfl, rfl, nonDup_of_marker_on_validInput hv hk m0⟩
theorem init_foot : HandlerFoot 2048 handleInitOracleAmm := by
  intro input accs ixLen s t hv hr h
  unfold handleInitOracleAmm ammPubkeyIsZero ammOptIxU64 at h
  svm_symexec +split h using [getClockSlot_foot, seed_foot, initLoop_foot]
  all_goals own_done 1856 slotIx hv hparse hreq.1 hreq_1.1.1

/-! ### Dispatch and account-database headlines -/
/-- **Compiled dispatch footprint**: every successful `OracleAmmMatcher.dispatch` (any opcode) entered with at
    least 2,048 bytes of stack room changes, at or above the entry stack pointer, only data of real slots owned by
    the matcher program itself. Memory below the entry stack pointer is exempt. -/
theorem oracleAmm_dispatch_foot : HandlerFoot 2048 OracleAmmMatcher.dispatch := by
  intro input accs ixLen s t hv hr h
  unfold OracleAmmMatcher.dispatch at h
  svm_symexec h
  svm_dispatch_cases h
  · exact init_foot hv hr h
  · exact quote_foot hv (by omega) h
  · exact reqExit_foot hv (by omega) h
  · exact cancelExit_foot hv (by omega) h
/-- **Foreign-account preservation**: under `AgaveTxBounds` and `CpiPolicyAgave` (both hypotheses of `TxPreserves`.
    `HandlerFoot.kept` needs only the first), a successful `OracleAmmMatcher` transaction commits every
    pre-existing account owned by another program unchanged. -/
theorem oracleAmm_dispatch_foreign_kept (progId : Pubkey) :
    TxPreserves progId (OracleAmmMatcher.dispatch ACC_MEM_LO) (fun _ => True) (fun _ => ForeignKept progId) :=
  oracleAmm_dispatch_foot.txPreserves (by decide) progId
/-- **Chain step**: ASSUMING `AgaveTxBounds c metas signers ix` and `CpiPolicyAgave progId hCpi`, any
    `OracleAmmMatcher` transaction, successful or reverted, keeps every foreign account. -/
theorem oracleAmm_exec_foreign_kept {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave progId hCpi) :
    ForeignKept progId c (executeChainTxnWithCpi c progId OracleAmmMatcher.dispatch metas signers ix hCpi) :=
  oracleAmm_dispatch_foot.exec (by decide) hB hPol

end Percolator.Verify.PromiseCompanionFootprintsC
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCompanionFootprintsC."
