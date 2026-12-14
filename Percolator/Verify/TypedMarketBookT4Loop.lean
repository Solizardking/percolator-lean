import Percolator.Verify.TypedMarketBookT4LoopAux

/-! Multi-market settlement loop `MultiMktBookRel` induction for Op 23 (`tradeWithMatcher`). -/

namespace Percolator.Verify.TypedMarketBookT4Loop

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ChainLegSum LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.FrameAuto LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Verify.TypedChainComposition TypedTradeWire3 TypedMarketSumsT1 TypedMarketSumsT3
open TypedMarketSumsT4 TypedChainSums TypedMarketSumsTransport TxCommitFrame Classical
open TypedMarketBookBase TypedMarketBookKernels1 TypedMarketBookTwoPfl TypedMarketBookTradeCore1
open TypedMarketBookTradeCore TypedMarketBookT3Commit TypedMarketBookT3

open TypedMarketBookT4LoopAux
export TypedMarketBookT4LoopAux (rPoolSum MultiMktBookRel)

private theorem settleBook_core {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId metas.length)
    {ctxBuf k argsBuf : Ptr} {i : UInt64} {s corePost s5 : SvmState} {mode : UInt8}
    (hikNat : i.toNat < k.toNat) (hMLen : 6 + k.toNat ≤ metas.length)
    (hArgs32Lt : argsBuf.toNat + 32 ≤ STACK_MEM_HI.toNat)
    (hRoom5 : 3368 ≤ s5.stackSp.toNat ∧ s5.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX)
    (market : Owned b ⟨6 + i.toNat, by omega⟩ Market.size MAGIC_MARKET)
    (left : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (hKeyRdI : readPubkey s (AccountView.keyPtr (b.slotPtr (6 + i.toNat))) = b.key ⟨6 + i.toNat, by omega⟩)
    (hPreMem16 : TypedTradeWire3.MemBelowBoundOr (argsBuf.toNat + 32) s s5 (fun _ => False))
    (hArgKey5 : s5.readU64 (argsBuf + TradeArgs.mktKeyOff) = AccountView.keyPtr (b.slotPtr (6 + i.toNat)))
    (run : (if mode == 4 then tradeNettedCore (b.dataPtr 0) (b.dataPtr (6 + i.toNat))
        (cond (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0) (b.dataPtr 1) (b.dataPtr 3))
        (cond (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0) (b.dataPtr 3) (b.dataPtr 1)) argsBuf
      else tradeCore (b.dataPtr 0) (b.dataPtr (6 + i.toNat))
        (cond (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0) (b.dataPtr 1) (b.dataPtr 3))
        (cond (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0) (b.dataPtr 3) (b.dataPtr 1)) argsBuf)
      s5 = .ok () corePost) :
    TwoPflBookRel (b.dataPtr 0) (b.dataPtr (6 + i.toNat)) (b.dataPtr 1) (b.dataPtr 3)
      (b.key ⟨6 + i.toNat, by omega⟩) s corePost ∧
    (Market.read s (b.dataPtr (6 + i.toNat))).status ≠ STATUS_RESOLVED := by
  have qfBase := owned_quad dex market left right (by simp +arith) (by simp) (by simp) (by simp +arith)
    (by simp +arith) (by simp)
  have hK0 := mktKeyOk_slot dex market left right hKeyRdI
  have hPreStack := hPreMem16.to_memStackOr hArgs32Lt
  have bPre := BookReadPres.of_stack qfBase hPreStack
  have hK5 : MktKeyOk (b.dataPtr 0) (b.dataPtr (6 + i.toNat)) (b.dataPtr 1) (b.dataPtr 3)
      (s5.readU64 (argsBuf + TradeArgs.mktKeyOff)) (b.key ⟨6 + i.toNat, by omega⟩) s5 :=
    hArgKey5.symm ▸ hK0.of_stack hPreStack
  obtain ⟨rCore, hNR5⟩ := dispatch_book _ qfBase hRoom5 hK5 run
  exact ⟨bPre.to_twoPfl.trans rCore, bPre.status ▸ hNR5⟩

private theorem stackRd_of_dirty {c metas signers ix progId}
    {b : TxSlotBundle c metas signers ix progId metas.length} {bound : Nat} {s t : SvmState}
    {slots : List Nat} (hMem : MemBelowBoundOr bound s t (b.inDirtyDataSlots slots))
    {p : UInt64} {off : Nat} (hLo : bound ≤ p.toNat) (hHi : p.toNat + off + 8 ≤ STACK_MEM_HI.toNat) :
    t.readU64 (p + UInt64.ofNat off) = s.readU64 (p + UInt64.ofNat off) := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hpo := u64_add_ofNat_toNat_noWrap (a := p) (k := off) (by omega)
  refine HandlerAuto.MemBelowBoundOr.readU64_eq_of_disj hMem (by omega) (by omega) fun x hx h => ?_
  obtain ⟨j, -, nd, hj⟩ := b.inDirtyDataSlots_sub_inDirtySlots h
  have := (b.slot_info nd).1
  simp only [inSpan, UInt64.reduceToNat] at hx
  unfold inSlotFull inSpanNat at hj
  omega

private theorem other_mkt_of_dirty {c metas signers ix progId}
    {b : TxSlotBundle c metas signers ix progId metas.length} {bound idx : Nat} {slots : List Nat}
    {s t : SvmState} (hBound : bound ≤ STACK_MEM_HI.toNat)
    (hMem : MemBelowBoundOr bound s t (b.inDirtyDataSlots slots))
    {slot : Fin metas.length} (hEq : slot.val = idx)
    (o : Owned b slot Market.size MAGIC_MARKET) (hNot : slot.val ∉ slots) :
    Market.read t (b.dataPtr idx) = Market.read s (b.dataPtr idx) := by
  subst hEq
  have sm : AccMemUnchanged s t (b.dataPtr slot.val) Market.size :=
    fun _ hx => (cleanSlotData b
      ((hMem.to_memStackOr hBound).weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
      o.nd hNot o.fits hx).symm
  exact Market.read_eq_of_mem_agree (owned_valid o) sm

private theorem settleBook_iter {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId metas.length)
    {mktArr ctxBuf k argsBuf : Ptr} {i : UInt64} {s corePost s5 : SvmState} {mode : UInt8}
    (hi8 : i < 8) (hikNat : i.toNat < k.toNat) (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hArgsFit : argsBuf.toNat + 32 ≤ ctxBuf.toNat) (hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat) (hSpLo : (8 - i.toNat) * 3368 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ argsBuf.toNat) (hCtx1 : s.readU64 (ctxBuf + 8) = mktArr)
    (hCtx3 : s.readU64 (ctxBuf + 24) = k) (hCtx4 : s.readU64 (ctxBuf + 32) = argsBuf)
    (dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX) (left : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (hMkt : ∀ j : Nat, (hj : j < k.toNat) → Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET)
    (hRd : ∀ j : Nat, i.toNat ≤ j → j < k.toNat →
      s.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j))
    (hKeyRd : ∀ j : Nat, (hj : j < k.toNat) → i.toNat ≤ j →
      readPubkey s (AccountView.keyPtr (b.slotPtr (6 + j))) = b.key ⟨6 + j, by omega⟩)
    (hPreMem16 : TypedTradeWire3.MemBelowBoundOr (argsBuf.toNat + 32) s s5 (fun _ => False))
    (hSp16 : s5.stackSp.toNat = s.stackSp.toNat)
    (hArgKey5 : s5.readU64 (argsBuf + TradeArgs.mktKeyOff) = AccountView.keyPtr (b.slotPtr (6 + i.toNat)))
    (run : (if mode == 4 then tradeNettedCore (b.dataPtr 0) (b.dataPtr (6 + i.toNat))
        (cond (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0) (b.dataPtr 1) (b.dataPtr 3))
        (cond (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0) (b.dataPtr 3) (b.dataPtr 1)) argsBuf
      else tradeCore (b.dataPtr 0) (b.dataPtr (6 + i.toNat))
        (cond (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0) (b.dataPtr 1) (b.dataPtr 3))
        (cond (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0) (b.dataPtr 3) (b.dataPtr 1)) argsBuf)
      s5 = .ok () corePost) :
    MultiMktBookRel b k.toNat hMLen s corePost ∧
    (8 - (i + 1).toNat) * 3368 ≤ corePost.stackSp.toNat ∧
    corePost.stackSp.toNat ≤ argsBuf.toNat ∧
    corePost.readU64 (ctxBuf + 8) = mktArr ∧
    corePost.readU64 (ctxBuf + 24) = k ∧
    corePost.readU64 (ctxBuf + 32) = argsBuf ∧
    (∀ j : Nat, (i + 1).toNat ≤ j → j < k.toNat →
      corePost.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j)) ∧
    (∀ j : Nat, (hj : j < k.toNat) → (i + 1).toNat ≤ j →
      readPubkey corePost (AccountView.keyPtr (b.slotPtr (6 + j))) = b.key ⟨6 + j, by omega⟩) := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
  have hI1 := LoopAuto.idx_succ_toNat hi8
  have hArgs32Lt : argsBuf.toNat + 32 ≤ STACK_MEM_HI.toNat := by omega
  have hRoom5 : 3368 ≤ s5.stackSp.toNat ∧ s5.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  have hCtxLo : argsBuf.toNat + 32 ≤ ctxBuf.toNat := hArgsFit
  have hCtx8Hi : ctxBuf.toNat + 8 + 8 ≤ STACK_MEM_HI.toNat := by omega
  have hCtx24Hi : ctxBuf.toNat + 24 + 8 ≤ STACK_MEM_HI.toNat := by omega
  have hCtx32Hi : ctxBuf.toNat + 32 + 8 ≤ STACK_MEM_HI.toNat := by omega
  have hMktLo : argsBuf.toNat + 32 ≤ mktArr.toNat := by omega
  have hSp5Le : s5.stackSp.toNat ≤ argsBuf.toNat := hSp16 ▸ hSpHi
  have hMktOff (j : Nat) (hj : j < k.toNat) : mktArr.toNat + j * 8 + 8 ≤ STACK_MEM_HI.toNat := by omega
  have hJGeI (j : Nat) (hge : (i + 1).toNat ≤ j) : i.toNat ≤ j := by omega
  have h6jLt (j : Nat) (hj : j < k.toNat) : 6 + j < metas.length := by omega
  have h6iLt : 6 + i.toNat < metas.length := h6jLt i.toNat hikNat
  have hNotIn (j : Nat) (hge : (i + 1).toNat ≤ j) : 6 + j ∉ [0, 6 + i.toNat, 1, 3] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have market := hMkt i.toNat hikNat
  have qfBase := owned_quad dex market left right (by simp +arith) (by simp) (by simp) (by simp +arith)
    (by simp +arith) (by simp)
  obtain ⟨q, _⟩ := tradeDispatch_spec _ qfBase hRoom5 run
  obtain ⟨rStep, hNRs⟩ := settleBook_core b hikNat hMLen hArgs32Lt hRoom5 dex market left right
    (hKeyRd i.toNat hikNat (Nat.le_refl _)) hPreMem16 hArgKey5 run
  have hSpNext : (8 - (i + 1).toNat) * 3368 ≤ s5.stackSp.toNat - 3368 := by
    rw [hI1, Nat.sub_add_eq, Nat.sub_one_mul, hSp16]
    exact Nat.sub_le_sub_right hSpLo 3368
  have hTotMem : MemBelowBoundOr (argsBuf.toNat + 32) s corePost (b.inDirtyDataSlots [0, 6 + i.toNat, 1, 3]) :=
    (hPreMem16.weaken (Nat.le_refl _) (fun _ hF => False.elim hF)).trans_same
      (MemBelowBoundOr.weaken (Nat.le_trans hSp5Le (Nat.le_add_right _ 32))
        (dataSlots_wall dex market left right) q.frame.mem)
  have hKeyPost (j : Nat) (hj : j < k.toNat) (hge : (i + 1).toNat ≤ j) :
      readPubkey corePost (AccountView.keyPtr (b.slotPtr (6 + j))) = b.key ⟨6 + j, h6jLt j hj⟩ :=
    keyPtr_pres_dirty rfl hArgs32Lt hTotMem (hMkt j hj).nd (hNotIn j hge) (hKeyRd j hj (hJGeI j hge))
  have other (j : Nat) (hj : j < k.toNat) (ne : j ≠ i.toNat) :
      Market.read corePost (b.dataPtr (6 + j)) = Market.read s (b.dataPtr (6 + j)) :=
    other_mkt_of_dirty hArgs32Lt hTotMem rfl (hMkt j hj) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega)
  have keyNe (j : Nat) (hj : j < k.toNat) (ne : j ≠ i.toNat) :
      b.key ⟨6 + j, h6jLt j hj⟩ ≠ b.key ⟨6 + i.toNat, h6iLt⟩ :=
    b.key_ne (fun h => ne (by simpa using congrArg Fin.val h)) (hMkt j hj).nd market.nd
  exact ⟨MultiMktBookRel.of_step (hMLen := hMLen) hikNat rStep hNRs other keyNe,
    Nat.le_trans hSpNext q.frame.stack.1, Nat.le_trans q.frame.stack.2 hSp5Le,
    (stackRd_of_dirty hTotMem hCtxLo hCtx8Hi).trans hCtx1,
    (stackRd_of_dirty hTotMem hCtxLo hCtx24Hi).trans hCtx3,
    (stackRd_of_dirty hTotMem hCtxLo hCtx32Hi).trans hCtx4,
    fun j hge hj => (stackRd_of_dirty hTotMem hMktLo (hMktOff j hj)).trans (hRd j (hJGeI j hge) hj),
    hKeyPost⟩

theorem settleBookRel {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId metas.length)
    {mktArr ctxBuf k argsBuf : Ptr} {i : UInt64} {s sEnd : SvmState}
    (hiLe : i.toNat ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hArgsFit : argsBuf.toNat + 32 ≤ ctxBuf.toNat) (hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat) (hSpLo : (8 - i.toNat) * 3368 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ argsBuf.toNat) (hCtx1 : s.readU64 (ctxBuf + 8) = mktArr)
    (hCtx3 : s.readU64 (ctxBuf + 24) = k) (hCtx4 : s.readU64 (ctxBuf + 32) = argsBuf)
    (dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX) (left : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (hMkt : ∀ j : Nat, (hj : j < k.toNat) → Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET)
    (hRd : ∀ j : Nat, i.toNat ≤ j → j < k.toNat →
      s.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j))
    (hKeyRd : ∀ j : Nat, (hj : j < k.toNat) → i.toNat ≤ j →
      readPubkey s (AccountView.keyPtr (b.slotPtr (6 + j))) = b.key ⟨6 + j, by omega⟩)
    (hOk : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf i s = .ok () sEnd) :
    MultiMktBookRel b k.toNat hMLen s sEnd := by
  induction i using settleMatcherOffersLoop.induct generalizing s with
  | case1 i hi8 ih =>
    have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
    rw [settleMatcherOffersLoop, dite_eq_left hi8] at hOk
    svm_peel_body hOk
    rcases TypedTradeAndLiqSpecs.ifRun hOk with ⟨hik, hOk⟩ | ⟨_, hOk⟩
    · have hikNat : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp (hCtx3 ▸ hik)
      have hI1 := LoopAuto.idx_succ_toNat hi8
      svm_peel_body hOk
      rw [hCtx1, hCtx4, show i * 8 = UInt64.ofNat (i.toNat * 8) by simp, hRd i.toNat (Nat.le_refl _) hikNat] at hOk
      generalize s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18)) = mode at hOk
      obtain ⟨⟨price, qty⟩, s11, hVal, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨-, -, -, -, -, -, -, -, hs11⟩ := TypedTradeAndLiqSpecs.matcherLeg_valid hVal
      subst s11
      svm_symexec hOk 5
      have hPreMem16 : TypedTradeWire3.MemBelowBoundOr (argsBuf.toNat + 32) s s₅ (fun _ => False) := by
        change SymExec.MemBelowBoundOr _ _ _ _
        svm_frame_close
      have hSp16 := Nat.le_antisymm hstack.2 hstack.1
      simp only [← Bool.cond_eq_ite (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0)] at hOk
      replace hOk := apply_ite (fun m : SolanaM Unit => m >>= _) (mode == 4) .. ▸ hOk
      obtain ⟨⟨⟩, corePost, run, hOk⟩ := (bind_ok_iff ..).mp hOk
      have hArgKey5 : s₅.readU64 (argsBuf + TradeArgs.mktKeyOff) =
          AccountView.keyPtr (b.slotPtr (6 + i.toNat)) := by svm_frame_close
      obtain ⟨mStep, hSp1, hSp2, hC1, hC3, hC4, hRd', hKeyPost⟩ :=
        settleBook_iter b hi8 hikNat hkLe hMLen hArgsFit hCtxMkt hMktHi hSpLo hSpHi hCtx1 hCtx3 hCtx4
          dex left right hMkt hRd hKeyRd hPreMem16 hSp16 hArgKey5 run
      exact mStep.trans (ih (by omega) hSp1 hSp2 hC1 hC3 hC4 dex left right hMkt hRd' hKeyPost hOk)
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
      exact MultiMktBookRel.refl b k.toNat hMLen sEnd
  | case2 i hi8 =>
    rw [settleMatcherOffersLoop, dite_eq_right hi8] at hOk
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
    exact MultiMktBookRel.refl b k.toNat hMLen sEnd

#print axioms settleBookRel

end Percolator.Verify.TypedMarketBookT4Loop

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookT4Loop."
