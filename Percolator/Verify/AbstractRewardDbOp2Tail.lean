import Percolator.Verify.AbstractRewardDbCpiInv
/-! Branch specs for `op2` (`handleSubmitBid`), `freshReceipt_spec`, and shared `transferSigned_default_ok`. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractRewardDbOp2Tail
open LeanSVM Input Verify MathSpecs CPI DoStep TxForward SvmPeel SlotFrameAuto Percolator RewardModule
open AbstractRewardTraceInv TypedRewardCompiledTrace AbstractRewardFullTrace AbstractRewardDbWorld
open AbstractRewardDbSlots AbstractRewardDbCpiInv
private theorem mems4 {a b c d : AccountView} (ha : ACC_MEM_LO.toNat ≤ a.toNat) (ha2 : a.toNat + 88 < 2 ^ 64)
    (hb : ACC_MEM_LO.toNat ≤ b.toNat) (hb2 : b.toNat + 88 < 2 ^ 64) (hc : ACC_MEM_LO.toNat ≤ c.toNat)
    (hc2 : c.toNat + 88 < 2 ^ 64) (hd : ACC_MEM_LO.toNat ≤ d.toNat) (hd2 : d.toNat + 88 < 2 ^ 64) :
    ∀ x ∈ [a, b, c, d], WireAuto.CpiBufAuto.inAccMem x 88 := fun x hx => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact inAcc_of _ ha ha2
  · exact inAcc_of _ hb hb2
  · exact inAcc_of _ hc hc2
  · exact inAcc_of _ hd hd2
theorem freshReceipt_spec {cfg ep rc bidder : AccountView} {epId : UInt64} {s t : SvmState}
    (rcV : SpanValid rc.dataPtr 120) (ckV : SpanValid cfg.keyPtr 32) (ekV : SpanValid ep.keyPtr 32)
    (dCK : spansDisjoint rc.dataPtr 120 cfg.keyPtr 32) (dEK : spansDisjoint rc.dataPtr 120 ep.keyPtr 32)
    (run : (do
      zeroWords rc.dataPtr 0 (BidOff.size >>> 3)
      storeU32 rc.dataPtr BidOff.magic MAGIC_BID
      pubkeyCopy (rc.dataPtr + BidOff.cfg) cfg.keyPtr
      pubkeyCopy (rc.dataPtr + BidOff.epochAcc) ep.keyPtr
      pubkeyCopy (rc.dataPtr + BidOff.bidder) bidder.keyPtr
      storeU64 rc.dataPtr BidOff.epochId epId) s = .ok () t) :
    MemStackOr s t (inSpan rc.dataPtr 120) ∧ StackStep s t 0 ∧
    (t.cpiHandler = s.cpiHandler ∧ t.callerSlotPrivileges = s.callerSlotPrivileges) ∧
    t.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_BID ∧
    readPubkey t (rc.dataPtr + BidOff.cfg) = readPubkey s cfg.keyPtr ∧
    readPubkey t (rc.dataPtr + BidOff.epochAcc) = readPubkey s ep.keyPtr ∧
    t.readU64 (rc.dataPtr + BidOff.epochId) = epId ∧ t.readU64 (rc.dataPtr + BidOff.amount) = 0 := by
  svm_symexec run
  have hZero := congrArg BidReceiptWords.amount (BidReceiptWords.zeroWords_read rc.dataPtr rcV hzero)
  have h120 : (120 : UInt64).toNat = 120 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hCfg1 : readPubkey s₃ (rc.dataPtr + BidOff.cfg) = readPubkey s₂ cfg.keyPtr := by
    have h1 := rcV.field_noWrap (off := BidOff.cfg) (w := 32) (by decide)
    have hOff : BidOff.cfg.toNat = 8 := rfl
    unfold spansDisjoint at dCK
    exact pubkeyCopy_read (spDisj h32 h32 (by omega)) h1.2.1 (Nat.le_of_lt ckV.2) hcopy
  have hEp1 : readPubkey s₄ (rc.dataPtr + BidOff.epochAcc) = readPubkey s₃ ep.keyPtr := by
    have h1 := rcV.field_noWrap (off := BidOff.epochAcc) (w := 32) (by decide)
    have hOff : BidOff.epochAcc.toNat = 40 := rfl
    unfold spansDisjoint at dEK
    exact pubkeyCopy_read (spDisj h32 h32 (by omega)) h1.2.1 (Nat.le_of_lt ekV.2) hcopy_1
  obtain ⟨_, hzH, hzP, _⟩ := zeroWords_inv 15 (BidOff.size >>> 3) rc.dataPtr 0 s s₁ rfl hzero
  have hc {a b : Ptr} {x y : SvmState} (h : pubkeyCopy a b x = .ok () y) :
      y.cpiHandler = x.cpiHandler ∧ y.callerSlotPrivileges = x.callerSlotPrivileges := by
    cases h
    exact ⟨rfl, rfl⟩
  have e2 : s₂.cpiHandler = s₁.cpiHandler ∧ s₂.callerSlotPrivileges = s₁.callerSlotPrivileges := hs₂ ▸ ⟨rfl, rfl⟩
  have e6 : t.cpiHandler = s₅.cpiHandler ∧ t.callerSlotPrivileges = s₅.callerSlotPrivileges := by
    subst t
    exact ⟨rfl, rfl⟩
  refine ⟨by svm_pres_close, by svm_pres_close,
    ⟨e6.1.trans ((hc hcopy_2).1.trans ((hc hcopy_1).1.trans ((hc hcopy).1.trans (e2.1.trans hzH)))),
     e6.2.trans ((hc hcopy_2).2.trans ((hc hcopy_1).2.trans ((hc hcopy).2.trans (e2.2.trans hzP))))⟩,
    by svm_pres_close,
    (by svm_pres_close : readPubkey t _ = readPubkey s₃ _).trans (hCfg1.trans (by svm_pres_close)),
    (by svm_pres_close : readPubkey t _ = readPubkey s₄ _).trans (hEp1.trans (by svm_pres_close)),
    by svm_pres_close, (by svm_pres_close : t.readU64 (rc.dataPtr + BidOff.amount) = s₁.readU64 _).trans hZero⟩
theorem bidCreditTail_default_ok {progId : Pubkey} {cfg ep rc bidder src esc mint tok : AccountView}
    {amount epId : UInt64} {s t : SvmState} (room : StackRoom s 377) (hHand : s.cpiHandler = defaultCpiHandler)
    (hTokId : accKey s tok = splTokenProgId ∨ accKey s tok = splToken2022ProgId)
    (hTokLo : ACC_MEM_LO.toNat ≤ tok.toNat) (hTokNW : tok.toNat + 88 < 2 ^ 64) (hSrcLo : ACC_MEM_LO.toNat ≤ src.toNat)
    (hSrcNW : src.toNat + 88 + (s.readU64 (src + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hEscLo : ACC_MEM_LO.toNat ≤ esc.toNat)
    (hEscNW : esc.toNat + 88 + (s.readU64 (esc + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hBidLo : ACC_MEM_LO.toNat ≤ bidder.toNat) (hBidNW : bidder.toNat + 88 < 2 ^ 64)
    (hDistinct : accKey s src ≠ accKey s esc) (hSlotsDisj : spansDisjoint src 253 esc 253)
    (hEpLo : ACC_MEM_LO.toNat ≤ ep.dataPtr.toNat) (hRcLo : ACC_MEM_LO.toNat ≤ rc.dataPtr.toNat)
    (epV : SpanValid ep.dataPtr 112) (rcV : SpanValid rc.dataPtr 120)
    (dEpRc : spansDisjoint ep.dataPtr 112 rc.dataPtr 120) (dEpEsc : spansDisjoint ep.dataPtr 112 (esc.dataPtr + 64) 8)
    (dRcEsc : spansDisjoint rc.dataPtr 120 (esc.dataPtr + 64) 8)
    (dEpXfer : ∀ x, inSpanNat (ep.dataPtr + EpochOff.totalBids) 8 x → ¬ SplTokenSpecs.SplTransferFootprintGen src esc x)
    (dRcXfer : ∀ x, inSpanNat (rc.dataPtr + BidOff.amount) 8 x → ¬ SplTokenSpecs.SplTransferFootprintGen src esc x)
    (run : bidCreditTail cfg ep rc bidder src esc mint tok amount epId s = .ok () t) :
    accOwner s src = splTokenProgId ∧ (splOwner s src = accKey s bidder ∨ s.readU32 (src.dataPtr + 72) = 1) ∧
    SplTokenSpecs.accCallerWritable s esc = true ∧
    s.readU64 (src + ABI.accDataLenOffset) = 165 ∧ s.readU64 (esc + ABI.accDataLenOffset) = 165 ∧
    (splBalance s esc).toNat < (splBalance t esc).toNat ∧ (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat =
    (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat + ((splBalance t esc).toNat - (splBalance s esc).toNat) ∧
    (t.readU64 (rc.dataPtr + BidOff.amount)).toNat =
    (s.readU64 (rc.dataPtr + BidOff.amount)).toNat + ((splBalance t esc).toNat - (splBalance s esc).toNat) ∧
    (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTokenSpecs.SplTransferFootprintGen src esc x →
    ¬ inSpan (ep.dataPtr + EpochOff.totalBids) 8 x → ¬ inSpan (rc.dataPtr + BidOff.amount) 8 x →
    t.mem x = s.mem x) := by
  obtain ⟨z, rec, newTot, newRec, hXfer, hRecSub, hRecPos, hTotNat, hAmtNat, _, hTMem⟩ := bidCreditTail_spec run
  have hMems := mems4 hSrcLo (by omega) hMintLo (by omega) hEscLo (by omega) hBidLo hBidNW
  rcases hTokId with hSpl | h22
  · have hSpLo : 376 ≤ s.stackSp.toNat := Nat.le_trans (by decide) room.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hAuthSrc, _, _, _, _, _, _, _, _, _, _,
      hEscWrt, _, hXMem, _, hSrcOwn, _, hSrcLen, hEscLen, _, _⟩ :=
      SplTokenSpecs.tokenTransferChecked_general_ok (defaultCpiHandler_satisfies_cpiPolicyAgave progId)
        hHand hSpLo room.2 hTokLo hTokNW hSpl hSrcLo hSrcNW hEscLo hEscNW hMintLo hMintNW hBidLo hBidNW
        hDistinct hSlotsDisj hXfer
    have hEpFld := epV.field_noWrap (off := EpochOff.totalBids) (w := 8) (by decide)
    have hRcFld := rcV.field_noWrap (off := BidOff.amount) (w := 8) (by decide)
    have hTailMem (x : Ptr) (h1 : ¬ inSpan (ep.dataPtr + EpochOff.totalBids) 8 x)
        (h2 : ¬ inSpan (rc.dataPtr + BidOff.amount) 8 x) : t.mem x = z.mem x := by
      rw [congrFun hTMem x, mem_writeU64_outside_span _ _ _ _ hRcFld.2.1 h2,
        mem_writeU64_outside_span _ _ _ _ hEpFld.2.1 h1]
    have h165 : (s.readU64 (esc + ABI.accDataLenOffset)).toNat = 165 := hEscLen ▸ rfl
    have h88e := addConst (p := esc) (c := 88) (n := 88) rfl (by omega)
    change esc.dataPtr.toNat = esc.toNat + 88 at h88e
    have h64e := addConst (p := esc.dataPtr) (c := 64) (n := 64) rfl (by omega)
    change (esc.dataPtr + 64).toNat = esc.dataPtr.toNat + 64 at h64e
    have hC : (8 : UInt64).toNat = 8 ∧ (64 : UInt64).toNat = 64 ∧ (112 : UInt64).toNat = 112 ∧
        (120 : UInt64).toNat = 120 ∧ EpochOff.totalBids.toNat = 64 ∧ BidOff.amount.toNat = 112 := by decide
    unfold spansDisjoint at dEpEsc dRcEsc dEpRc
    rw [hC.2.2.1, hC.1] at dEpEsc
    rw [hC.2.2.2.1, hC.1] at dRcEsc
    rw [hC.2.2.1, hC.2.2.2.1] at dEpRc
    have hEscUnch : splBalance t esc = splBalance z esc := by
      change t.readU64 (esc.dataPtr + 64) = z.readU64 (esc.dataPtr + 64)
      exact u64_eq_of_range (by omega) fun x h1 h2 => hTailMem x
        (outSp hEpFld.1 hC.1 (by omega) h1 h2) (outSp hRcFld.1 hC.1 (by omega) h1 h2)
    have hDisjER : spansDisjoint (rc.dataPtr + BidOff.amount) 8 (ep.dataPtr + EpochOff.totalBids) 8 :=
      spDisj hC.1 hC.1 (by omega)
    have hTotEq : t.readU64 (ep.dataPtr + EpochOff.totalBids) = newTot := by
      rw [readU64_eq_of_mem_eq (fun _ _ => congrFun hTMem _),
        readU64_writeU64_disjoint_span _ _ _ _ hRcFld.2.1 hEpFld.2.1 hDisjER, SvmState.readU64_writeU64_same]
    have hAmtEq : t.readU64 (rc.dataPtr + BidOff.amount) = newRec := by
      rw [readU64_eq_of_mem_eq (fun _ _ => congrFun hTMem _), SvmState.readU64_writeU64_same]
    have hEpPre := u64_eq_of_range hEpFld.2.1 fun x h1 h2 => hXMem x (by omega) (dEpXfer x ⟨h1, h2⟩)
    have hRcPre := u64_eq_of_range hRcFld.2.1 fun x h1 h2 => hXMem x (by omega) (dRcXfer x ⟨h1, h2⟩)
    exact ⟨hSrcOwn, hAuthSrc, hEscWrt, hSrcLen, hEscLen, hEscUnch ▸ by omega,
      by rw [hTotEq, hTotNat, hEpPre, hEscUnch, hRecSub], by rw [hAmtEq, hAmtNat, hRcPre, hEscUnch, hRecSub],
      fun x hx hNx hNe hNr => (hTailMem x hNe hNr).trans (hXMem x hx hNx)⟩
  · exact False.elim (tokenTransferChecked_not_2022 room hTokLo hTokNW hMems hHand h22 hXfer)
theorem transferSigned_default_ok {progId : Pubkey} {tok src mint dst auth : AccountView}
    {amount : UInt64} {dec : UInt8} {tagU32 : UInt32} {seedPtr : Ptr} {bump : UInt8} {s t : SvmState}
    (room : StackRoom s 449) (hHand : s.cpiHandler = defaultCpiHandler)
    (hTokId : accKey s tok = splTokenProgId ∨ accKey s tok = splToken2022ProgId)
    (hTokLo : ACC_MEM_LO.toNat ≤ tok.toNat) (hTokNW : tok.toNat + 88 < 2 ^ 64) (hSrcLo : ACC_MEM_LO.toNat ≤ src.toNat)
    (hSrcNW : src.toNat + 88 + (s.readU64 (src + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dst.toNat)
    (hDstNW : dst.toNat + 88 + (s.readU64 (dst + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ auth.toNat) (hAuthNW : auth.toNat + 88 < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ seedPtr.toNat) (hSeedNW : seedPtr.toNat + 32 < 2 ^ 64)
    (hDistinct : accKey s src ≠ accKey s dst) (hSlotsDisj : spansDisjoint src 253 dst 253)
    (hNoDel : s.readU32 (src.dataPtr + 72) = 0)
    (run : CPI.tokenTransferCheckedSigned tok src mint dst auth amount dec tagU32 seedPtr bump s = .ok () t) :
    t.stackSp = s.stackSp - 448 ∧ amount.toNat ≤ (splBalance s src).toNat ∧
    (splBalance s dst).toNat + amount.toNat < 2 ^ 64 ∧
    splBalance t src = splBalance s src - amount ∧ splBalance t dst = splBalance s dst + amount ∧
    SplTokenSpecs.accCallerWritable s src = true ∧ SplTokenSpecs.accCallerWritable s dst = true ∧
    accOwner s dst = splTokenProgId ∧ s.readU64 (src + ABI.accDataLenOffset) = 165 ∧
    s.readU64 (dst + ABI.accDataLenOffset) = 165 ∧ (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ SplTokenSpecs.SplTransferFootprintTight src dst x → t.mem x = s.mem x) := by
  have hMems := mems4 hSrcLo (by omega) hMintLo (by omega) hDstLo (by omega) hAuthLo hAuthNW
  rcases hTokId with hSpl | h22
  · obtain ⟨hSp, _, _, _, hLe, hAdd, hSubS, hAddD, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hWS, hWD, _, _, hTight, _, hDstOwn, hSrcLen, hDstLen, _, _⟩ :=
      SplTokenSpecs.tokenTransferCheckedSigned_general_ok (defaultCpiHandler_satisfies_cpiPolicyAgave progId)
        hHand room.1 room.2 hTokLo hTokNW hSpl hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW
        hSeedLo hSeedNW hDistinct hSlotsDisj run
    exact ⟨hSp, hLe, hAdd, hSubS, hAddD, hWS, hWD, hDstOwn, hSrcLen, hDstLen, hTight hNoDel⟩
  · exact False.elim (tokenTransferCheckedSigned_not_2022 room hTokLo hTokNW hMems hHand h22 run)
end Percolator.Verify.AbstractRewardDbOp2Tail
open Lean Elab Command in #eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardDbOp2Tail."
