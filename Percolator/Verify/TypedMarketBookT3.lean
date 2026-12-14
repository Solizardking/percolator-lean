import Percolator.Verify.TypedMarketBookT3Commit

/-! Op 11 (`trade`) preserves `MarketBookInv` and `nextMarketId` (Issue #146). -/

namespace Percolator.Verify.TypedMarketBookT3

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCommitAuto TypedTradeWire3
open TxCommitFrame Classical
open TypedMarketSumsTransport TypedMarketSumsT1 TypedMarketSumsT3
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open TypedMarketBookBase TypedMarketBookTwoPfl TypedMarketBookTradeCore1 TypedMarketBookTradeCore
open TypedMarketBookT3Commit

private theorem pure_ite_bind' {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM α} [SvmPeel.PureOp a]
    [SvmPeel.PureOp b] {f : α → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if c then a >>= f else b >>= f) s = .ok r s') : ∃ v, f v s = .ok r s' := by
  split at h
  all_goals exact (SvmPeel.bind_pureM_ok h).imp fun _ => And.right

private theorem nextCursor_state {p : Ptr} {s s' : SvmState} {v : Ptr}
    (h : AccountView.nextCursor p s = .ok v s') : s' = s := by
  unfold AccountView.nextCursor at h
  obtain ⟨_, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
  cases (rawLoadU8_ok_iff ..).mp h1 |>.2
  split at h2
  · obtain ⟨_, s2, h3, h4⟩ := (bind_ok_iff ..).mp h2
    cases (rawLoadU64_ok_iff ..).mp h3 |>.2
    exact ((pure_ok_iff ..).mp h4).2
  · exact ((pure_ok_iff ..).mp h2).2

private theorem trade_tail_book {d m pL pS mktSlot progId trailStart trailCnt qty execP : Ptr}
    {mode : UInt8} {mk : Pubkey} {s sPost : SvmState}
    (qf : QuadFrame d m pL pS) (hLo : 3456 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : MktKeyOk d m pL pS (AccountView.keyPtr mktSlot) mk s)
    (hRun : (do
      let mktArr ← stackAlloc 8
      storeU64 mktArr 0 mktSlot
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 progId
      storeU64 freshCtx 8 mktArr
      storeU64 freshCtx 16 1
      storeU64 freshCtx 24 trailStart
      storeU64 freshCtx 32 trailCnt
      let args ← stackAlloc 40
      storeU64 args 0 (AccountView.keyPtr mktSlot)
      storeU64 args 8 mode.toUInt64
      storeU8 args 9 1
      storeU64 args 16 qty
      storeU64 args 24 execP
      storeU64 args 32 freshCtx
      if mode == 4 then tradeNettedCore d m pL pS args
      else tradeCore d m pL pS args) s = .ok () sPost) :
    TwoPflBookRel d m pL pS mk s sPost ∧ (Market.read s m).status ≠ STATUS_RESOLVED := by
  svm_symexec hRun 15
  have mem0 : SymExec.MemBelowSpOr s s₁₅ (fun _ => False) := by svm_frame_close
  have hArgKey : s₁₅.readU64 (args + TradeArgs.mktKeyOff) = AccountView.keyPtr mktSlot := by svm_frame_close
  have b0 := BookReadPres.of_stack qf (mem0.to_memStackOr hHi)
  have hK15 : MktKeyOk d m pL pS (s₁₅.readU64 (args + TradeArgs.mktKeyOff)) mk s₁₅ :=
    hArgKey.symm ▸ hK.of_stack (mem0.to_memStackOr hHi)
  have st15 := hstack
  unfold StackStep at st15
  obtain ⟨hRel, hNR⟩ := dispatch_book (tl := true) qf ⟨by omega, by omega⟩ hK15 hRun
  exact ⟨b0.to_twoPfl.trans hRel, b0.status ▸ hNR⟩

private theorem trade_book_rel (w : TypedWorld)
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (mk : Pubkey)
    (hRun : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (qf : QuadFrame ((fullBundle hB w.progId).dataPtr 0) ((fullBundle hB w.progId).dataPtr 1)
      ((fullBundle hB w.progId).dataPtr 2) ((fullBundle hB w.progId).dataPtr 4))
    (hK : MktKeyOk ((fullBundle hB w.progId).dataPtr 0) ((fullBundle hB w.progId).dataPtr 1)
      ((fullBundle hB w.progId).dataPtr 2) ((fullBundle hB w.progId).dataPtr 4)
      (AccountView.keyPtr ((fullBundle hB w.progId).slotPtr 1))
      mk ((fullBundle hB w.progId).sPreCpi hCpi)) :
    (TwoPflBookRel ((fullBundle hB w.progId).dataPtr 0) ((fullBundle hB w.progId).dataPtr 1)
      ((fullBundle hB w.progId).dataPtr 2) ((fullBundle hB w.progId).dataPtr 4)
      mk ((fullBundle hB w.progId).sPreCpi hCpi) sPost ∧
    (Market.read ((fullBundle hB w.progId).sPreCpi hCpi) ((fullBundle hB w.progId).dataPtr 1)).status ≠
      STATUS_RESOLVED) ∧
    (Market.read ((fullBundle hB w.progId).sPreCpi hCpi) ((fullBundle hB w.progId).dataPtr 1)).dex =
      readPubkey ((fullBundle hB w.progId).sPreCpi hCpi)
        (AccountView.keyPtr ((fullBundle hB w.progId).slotPtr 0)) ∧
    (PortfolioHeader.read ((fullBundle hB w.progId).sPreCpi hCpi) ((fullBundle hB w.progId).dataPtr 2)).dex =
      readPubkey ((fullBundle hB w.progId).sPreCpi hCpi)
        (AccountView.keyPtr ((fullBundle hB w.progId).slotPtr 0)) ∧
    (PortfolioHeader.read ((fullBundle hB w.progId).sPreCpi hCpi) ((fullBundle hB w.progId).dataPtr 4)).dex =
      readPubkey ((fullBundle hB w.progId).sPreCpi hCpi)
        (AccountView.keyPtr ((fullBundle hB w.progId).slotPtr 0)) := by
  let b := fullBundle hB w.progId
  change handleTrade ACC_MEM_LO (b.sPreCpi hCpi) = .ok () sPost at hRun
  unfold handleTrade at hRun
  obtain ⟨accs, _, unpack, hRun⟩ := (bind_ok_iff ..).mp hRun
  unfold TradePrefixAccs.unpack at unpack
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, parse, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, len, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := (b.validInputWithCpi hCpi).parse6_ok parse
  rw [show b.specs.length = metas.length from txAccSpecs_length c metas signers] at len
  svm_symexec unpack 15 using [@AccountView.requireNonDup, @LeanSVM.requireNonDup]
  obtain ⟨_, _, dup, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, -⟩ := (AccountView.resolveDup_ok_iff ..).mp dup
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp unpack
  svm_symexec hRun 12
  svm_peel_body hRun with guards
  refine ⟨?_, hkey, hkey_1, hkey_2⟩
  have hLo : 3456 ≤ (b.sPreCpi hCpi).stackSp.toNat := (by decide : 3456 ≤ STACK_MEM_HI.toNat)
  have hHi : (b.sPreCpi hCpi).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  obtain ⟨_, hRun⟩ := pure_ite_bind' hRun
  svm_peel_body hRun
  have qf' : QuadFrame (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 2))
      (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 4)) := qf
  have hK' : MktKeyOk (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 2))
      (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 4))
      (AccountView.keyPtr (accPtr ACC_MEM_LO b.specs 1))
      mk (b.sPreCpi hCpi) := hK
  rcases TypedTradeAndLiqSpecs.ifRun hRun with ⟨_, hRun⟩ | ⟨_, hRun⟩
  · obtain ⟨_, _, h1, hRun⟩ := (bind_ok_iff ..).mp hRun
    cases nextCursor_state h1
    obtain ⟨_, _, h2, hRun⟩ := (bind_ok_iff ..).mp hRun
    cases nextCursor_state h2
    exact trade_tail_book qf' hLo hHi hK' hRun
  · obtain ⟨_, _, hRun⟩ := SvmPeel.bind_pureM_ok hRun
    exact trade_tail_book qf' hLo hHi hK' hRun

/-- Op 11 (`trade`) preserves `MarketBookInv` and `nextMarketId`. -/
theorem trade_preserves_marketBookInv (w : TypedWorld) {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (inv : w.Inv c) (hB : AgaveTxBounds c metas signers ix)
    (run : LiveOp.trade.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (hBook : MarketBookInv w.progId w.dexKey c) :
    MarketBookInv w.progId w.dexKey (commitTx c metas signers sPost) ∧
    (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)).nextMarketId =
      (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId := by
  obtain ⟨len, _, dex, mkt, left, right, body, _⟩ := handleTrade_credit_spec w hB run
  let b := fullBundle hB w.progId
  have qf := owned_quad dex mkt left right (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hK := mktKeyOk_of_owned dex mkt left right hCpi
  have h0 : 0 < metas.length := Nat.lt_of_lt_of_le (by decide) len
  have h1 : 1 < metas.length := Nat.lt_of_lt_of_le (by decide) len
  have h5 : 5 ≤ metas.length := Nat.le_trans (by decide) len
  obtain ⟨⟨R, hNotRes0⟩, linkM, linkL, linkR⟩ := trade_book_rel w hB (b.key ⟨1, h1⟩) run qf hK
  have mem : MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2, 4]) :=
    (body.frame.to_memStackOr (Nat.le_refl _)).weaken (dataSlots_wall dex mkt left right)
  have hKey0 : readPubkey (b.sPreCpi hCpi) (AccountView.keyPtr (b.slotPtr 0)) =
      b.key ⟨0, h0⟩ :=
    (readPubkey_mem_eq (b.sPreCpi_mem hCpi) (AccountView.keyPtr (b.slotPtr 0))).trans
      (b.lift_read_keyPtr (i := ⟨0, h0⟩) dex.nd)
  obtain ⟨_, hM, hL, hR, _⟩ := body.effect
  have hLM : (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)).dex = b.key ⟨0, h0⟩ := linkM.trans hKey0
  have hLL : (PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2)).dex = b.key ⟨0, h0⟩ := linkL.trans hKey0
  have hLR : (PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 4)).dex = b.key ⟨0, h0⟩ := linkR.trans hKey0
  exact trade_book_commit (w := w) (hCpi := hCpi) b h5 dex mkt left right qf inv hBook mem
    hM hL hR hLM hLL hLR hNotRes0 R

#print axioms trade_preserves_marketBookInv

end Percolator.Verify.TypedMarketBookT3

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookT3."
