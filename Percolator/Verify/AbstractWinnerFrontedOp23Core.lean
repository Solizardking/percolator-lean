import Percolator.Verify.AbstractOp23LpGrowTwoTxLink
import Percolator.Verify.AbstractVaultLpOracleAmmFront
import Percolator.Verify.AbstractOp23SettledOracleAmmHyps
import Percolator.Verify.AbstractOp23SettledDispatchOffer
import LeanSVM.Verify.TxCommitFrame
import LeanSVM.Verify.TypedArrayAuto
import LeanSVM.Verify.Hygiene

/-!
`SvmState`-level Op 23 (`handleTradeWithMatcher` + `OracleAmmMatcher` CPI) dispatch and frame
helpers for `mode = 1` and BOTH taker directions (`takerIsLong = 1` closing Long,
`takerIsLong = 0` closing Short), preserving all sibling legs (Issues #162 and #168).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractWinnerFrontedOp23Core

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.ChainLiveness LeanSVM.Verify.TypedArrayAuto
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractReduceOnlyMatcherFront
open Percolator.Verify.AbstractReduceOnlyMultiFresh Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractEntrypointDispatch
open Percolator.Verify.AbstractTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.TypedOp23BatchDispatch
open Percolator.Verify.TypedOp23OracleAmmQuote
open Percolator.Verify.TypedOp23OracleAmmDispatch Percolator.Verify.AbstractOp23LpGrowTwoTxLink
open Percolator.Verify.AbstractVaultLpOracleAmmFront
open Percolator.Verify.AbstractOp23SettledMath Percolator.Verify.AbstractOp23SettledHyps
open Percolator.Verify.AbstractOp23SettledDispatchOffer Percolator.Verify.AbstractOp23SettledOracleAmmHyps

/-- Canonical 8-account meta list for single-market Op 23 against `OracleAmmMatcher`:
    `[dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx, mkt, feed]`. -/
def op23AmmMetas (dexKey pflWKey ownerWKey lpPflKey matcherProgKey matcherCtxKey mktKey feedKey : Pubkey) :
    List TxAccMeta :=
  [⟨dexKey, true⟩, ⟨pflWKey, true⟩, ⟨ownerWKey, false⟩, ⟨lpPflKey, true⟩,
   ⟨matcherProgKey, false⟩, ⟨matcherCtxKey, true⟩, ⟨mktKey, true⟩, ⟨feedKey, false⟩]

/-- Dirty slots written by Op 23 (`dex`, `takerPfl`, `lpPfl`, `matcherCtx`, `mkt`). -/
def op23Dirty : List (Fin 8) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]

/-- Taker's post-trade header/leg and LP's post-trade header for `mode = 1` (both taker sides). -/
def postTradeTakerHdr (M : Market) (HL HS : PortfolioHeader) (LL LS : Leg)
    (fq px curSlot : UInt64) (takerIsLong : UInt8) : PortfolioHeader :=
  if takerIsLong = 1 then postTradeHdrL M HL HS LL LS fq px curSlot
  else postTradeHdrS M HL HS LL LS fq px curSlot
def postTradeLpHdr (M : Market) (HL HS : PortfolioHeader) (LL LS : Leg)
    (fq px curSlot : UInt64) (takerIsLong : UInt8) : PortfolioHeader :=
  if takerIsLong = 1 then postTradeHdrS M HL HS LL LS fq px curSlot
  else postTradeHdrL M HL HS LL LS fq px curSlot
def postTradeTakerLeg (M : Market) (HL HS : PortfolioHeader) (LL LS : Leg)
    (fq curSlot : UInt64) (takerIsLong : UInt8) : Leg :=
  if takerIsLong = 1 then postTradeLegL M HL HS LL LS fq curSlot
  else postTradeLegS M HL HS LL LS fq curSlot

theorem op23_writable {c : Chain}
    {dexKey pflWKey ownerWKey lpPflKey matcherProgKey matcherCtxKey mktKey feedKey : Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c (op23AmmMetas dexKey pflWKey ownerWKey lpPflKey matcherProgKey
      matcherCtxKey mktKey feedKey) [ownerWKey] ix pid 8)
    (hNd : ∀ i : Fin 8, b.nonDup i = true) :
    ∀ j ∈ op23Dirty, WritableSlot b j := by
  intro j hj
  refine ⟨hNd j, ?_⟩
  simp only [op23Dirty, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl
  all_goals exact metaIsWritable_of_getElem _ _ rfl

theorem op23_absent {c : Chain}
    {dexKey pflWKey ownerWKey lpPflKey matcherProgKey matcherCtxKey mktKey feedKey : Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c (op23AmmMetas dexKey pflWKey ownerWKey lpPflKey matcherProgKey
      matcherCtxKey mktKey feedKey) [ownerWKey] ix pid 8) :
    CoversAbsentWritable b op23Dirty := by
  intro key hClean _
  simp only [dirtyKeys, op23Dirty, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hClean
  obtain ⟨h0, h1, h3, h5, h6⟩ := hClean
  have hNe : dexKey ≠ key ∧ pflWKey ≠ key ∧ lpPflKey ≠ key ∧ matcherCtxKey ≠ key ∧ mktKey ≠ key :=
    ⟨Ne.symm h0, Ne.symm h1, Ne.symm h3, Ne.symm h5, Ne.symm h6⟩
  simp only [metaIsWritable, op23AmmMetas, List.any_cons, List.any_nil, Bool.or_false,
    Bool.and_false, Bool.and_true, beq_eq_false_iff_ne.mpr hNe.1, beq_eq_false_iff_ne.mpr hNe.2.1,
    beq_eq_false_iff_ne.mpr hNe.2.2.1, beq_eq_false_iff_ne.mpr hNe.2.2.2.1,
    beq_eq_false_iff_ne.mpr hNe.2.2.2.2]

theorem quadWall_sub_dirty {c : Chain}
    {dexKey pflWKey ownerWKey lpPflKey matcherProgKey matcherCtxKey mktKey feedKey : Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c (op23AmmMetas dexKey pflWKey ownerWKey lpPflKey matcherProgKey
      matcherCtxKey mktKey feedKey) [ownerWKey] ix pid 8)
    (hNd : ∀ i : Fin 8, b.nonDup i = true)
    (hSz0 : Dex.size.toNat ≤ (b.acct ⟨0, by decide⟩).data.size)
    (hSz1 : portfolioLayout.totalSize.toNat ≤ (b.acct ⟨1, by decide⟩).data.size)
    (hSz3 : portfolioLayout.totalSize.toNat ≤ (b.acct ⟨3, by decide⟩).data.size)
    (hSz6 : Market.size.toNat ≤ (b.acct ⟨6, by decide⟩).data.size)
    {x : Ptr} (hx : QuadWall (b.dataPtr 0) (b.dataPtr 6) (b.dataPtr 1) (b.dataPtr 3) x) :
    dirtyData b op23Dirty x := by
  have add0 (p : Ptr) : p + 0 = p := u64_add_0 p
  rcases hx with hD | hM | hL | hS
  · exact in_dirtyData (i := ⟨0, by decide⟩) (by simp [op23Dirty]) (hNd _) (off := 0) (size := Dex.size)
      (by simpa using hSz0) (by simpa [add0] using hD)
  · exact in_dirtyData (i := ⟨6, by decide⟩) (by simp [op23Dirty]) (hNd _) (off := 0) (size := Market.size)
      (by simpa using hSz6) (by simpa [add0] using hM)
  · exact in_dirtyData (i := ⟨1, by decide⟩) (by simp [op23Dirty]) (hNd _) (off := 0) (size := PflOff.size)
      (by simpa [show PflOff.size.toNat = portfolioLayout.totalSize.toNat from rfl] using hSz1)
      (by simpa [add0] using hL)
  · exact in_dirtyData (i := ⟨3, by decide⟩) (by simp [op23Dirty]) (hNd _) (off := 0) (size := PflOff.size)
      (by simpa [show PflOff.size.toNat = portfolioLayout.totalSize.toNat from rfl] using hSz3)
      (by simpa [add0] using hS)

theorem leg_readback_eq {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    {b : TxSlotBundle c metas signers ix pid n} {sPost : SvmState} {i : Fin n}
    (rb : SlotReadback b sPost i) (hSz : portfolioLayout.totalSize.toNat ≤ (b.acct i).data.size)
    {j : Nat} (hj : j < 8) :
    portfolioLayout.readSlotBytes ((commitTx c metas signers sPost).acctOrEmpty (b.key i)).data j =
      Leg.read sPost (legPtrAt (b.dataPtr i.val) (UInt64.ofNat j)) := by
  have h := (StructArrayLens.slotReadback_codec (L := legLayout) portfolioLayout.elem
    rb hSz (by decide) hj).symm
  rwa [show legLayout.elemPtr (b.dataPtr i.val) j = legPtrAt (b.dataPtr i.val) (UInt64.ofNat j) by
    rw [ArrayLayout.elemPtr_eq_slotAddr]
    rfl] at h

theorem leg_read_pre_of_mcFrame {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPre sCore : SvmState}
    (b : TxSlotBundle c metas signers ix pid 8) (hNd : ∀ i : Fin 8, b.nonDup i = true)
    (hPre : sPre.mem = b.sPre.mem) (hSz1 : (b.acct ⟨1, by decide⟩).data.size = 976)
    (hMc : MemStackOr sPre sCore (dirtyData b [⟨5, by decide⟩])) {j : Nat} (hj : j < 8) :
    Leg.read sCore (legPtrAt (b.dataPtr 1) (UInt64.ofNat j)) =
      Leg.read b.sPre (legPtrAt (b.dataPtr 1) (UInt64.ofNat j)) := by
  have hDisj := slotDisjoint (b := b) (i := ⟨1, by decide⟩) (j := ⟨5, by decide⟩)
    (by decide) (hNd _) (hNd _)
  have hSpan1 : SpanValid (b.dataPtr 1) (UInt64.ofNat 976) := by
    have h := (b.slot_spanValid (hNd ⟨1, by decide⟩)).1
    rwa [hSz1] at h
  have hJ : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt (Nat.lt_trans hj (by decide))
  have hMul : (UInt64.ofNat j * Leg.size).toNat = j * 104 := by
    rw [UInt64.toNat_mul, hJ, show Leg.size.toNat = 104 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have hEnd : (b.dataPtr 1).toNat + 976 < 2 ^ 64 := hSpan1.2
  have hLegBase : (legPtrAt (b.dataPtr 1) (UInt64.ofNat j)).toNat = (b.dataPtr 1).toNat + 144 + j * 104 := by
    unfold legPtrAt slotAddr
    have hHdr : PortfolioHeader.size.toNat = 144 := rfl
    have hA : (b.dataPtr 1 + PortfolioHeader.size).toNat = (b.dataPtr 1).toNat + 144 :=
      u64_add_toNat_noWrap (by omega)
    have hSum : (b.dataPtr 1 + PortfolioHeader.size).toNat +
        (UInt64.ofNat j * Leg.size).toNat < 2 ^ 64 := by
      rw [hA, hMul]
      omega
    rw [u64_add_toNat_noWrap hSum, hA, hMul]
  have hSpanLo := hSpan1.1
  have hLgSz : portfolioLayout.elem.size.toNat = 104 := rfl
  refine portfolioLayout.elem.read_local ⟨by omega, by omega⟩ (fun x hx => ?_)
  refine ((hMc x ?_).trans (congrFun hPre x)).symm
  intro hBad
  rcases hBad with hStk | ⟨k, hk, _, hIn⟩
  · unfold inSpan at hx
    omega
  · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
    have hk' : k = ⟨5, by decide⟩ := Fin.ext hk
    subst hk'
    unfold inSpan at hx
    unfold inSpanNat at hIn
    have hOff88 : ABI.accDataOffset.toNat = 88 := rfl
    have hI1 := (b.slot_info (hNd ⟨1, by decide⟩)).2.1
    have hI5 := (b.slot_info (hNd ⟨5, by decide⟩)).2.1
    dsimp only at hI1 hI5 hDisj hIn
    have hDp1 : (b.dataPtr 1).toNat = (b.slotPtr 1).toNat + 88 := u64_add_toNat_noWrap (by omega)
    have hDp5 : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 := u64_add_toNat_noWrap (by omega)
    unfold SlotDisjoint at hDisj
    dsimp only at hDisj
    rw [hSz1] at hDisj
    omega

/-- Abstract `SvmState`-level Op 23 dispatch for `mode = 1` and BOTH taker directions
    (`takerIsLong = 1` closing Long, `takerIsLong = 0` closing Short). -/
theorem op23_dispatch_both_sides {input : Ptr} {s sM sC : SvmState}
    {f : MatcherFront} {px fq : UInt64} {n : UInt64} {acc : AccountView}
    {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (front : matcherFront input s = .ok f sM)
    (syscall : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC)
    (hCtxSpan : SpanValid f.mcData AmmOff.size)
    (mcRet : sC.readU32 (f.mcData + AmmOff.magic) = MAGIC_MRET ∧
      sC.readU32 (f.mcData + AmmOff.status) = 0 ∧
      sC.readU64 (f.mcData + AmmOff.seq) = f.reqSeq ∧
      sC.readU64 (f.mcData + AmmOff.quotesBase) = px ∧
      sC.readU64 (f.mcData + (AmmOff.quotesBase + 8)) = fq)
    (tail : SettledMatcherTailReady f sC px fq)
    (hMode : tail.offer.mode = 1)
    (hSide : tail.offer.takerIsLong = 1 ∨ tail.offer.takerIsLong = 0)
    (hQuoteOk : 0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat ∧ 0 < fq.toNat ∧
      fq.toNat ≤ tail.offer.maxQty.toNat ∧ offerLimitOk px tail.offer.limitPrice 1 tail.offer.takerIsLong)
    (H : SettledMultiHyps 752 1 f.dData (AccountView.dataPtr tail.offer.mkt)
      (offerLongPfl f.takerData f.lpData 1 tail.offer.takerIsLong)
      (offerShortPfl f.takerData f.lpData 1 tail.offer.takerIsLong)
      tail.offer.argsBuf tail.sCore)
    (parse : parseIxOnly input s = .ok (n, acc, ix, pid) s)
    (len : 1 ≤ ix.len.toNat) (opcode : s.readU8 ix.ptr = 23) :
    let side := tail.offer.takerIsLong
    let slotT := if side = 1 then H.slotL else H.slotS
    ∃ t1 : SvmState,
      handleTradeWithMatcher input s = .ok () t1 ∧
      Core.dispatch input s = .ok () t1 ∧
      Core.entrypoint input s = (0, t1) ∧
      MemStackOr tail.sLoop tail.sCore (fun _ => False) ∧
      MemStackOr tail.sCore t1 (QuadWall f.dData (AccountView.dataPtr tail.offer.mkt) f.takerData f.lpData) ∧
      SettledTradeOutcome f.dData (AccountView.dataPtr tail.offer.mkt)
        (offerLongPfl f.takerData f.lpData 1 side) (offerShortPfl f.takerData f.lpData 1 side)
        H.qty H.execPrice tail.sCore.slot H.D H.M H.HL H.HS H.LL H.LS H.slotL H.slotS t1 ∧
      H.qty = fq ∧ H.execPrice = px ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ slotT →
        Leg.read t1 (legPtrAt f.takerData j) = Leg.read tail.sCore (legPtrAt f.takerData j)) := by
  have hHdr := validateMatcherHeader_of_oracleAmm mcRet.1 mcRet.2.1 mcRet.2.2.1
  have pxLoop : tail.sLoop.readU64 (tail.offer.mcData + 16 + 0 * 16) = px := by
    rw [show tail.offer.mcData + 16 + 0 * 16 = f.mcData + AmmOff.quotesBase by
      rw [tail.context]
      change f.mcData + 16 + 0 * 16 = f.mcData + 16
      simp,
      rd64 tail.frame hCtxSpan (show AmmOff.quotesBase.toNat + 8 ≤ AmmOff.size.toNat by decide)]
    exact mcRet.2.2.2.1
  have fqLoop : tail.sLoop.readU64 (tail.offer.mcData + 16 + 0 * 16 + 8) = fq := by
    rw [show tail.offer.mcData + 16 + 0 * 16 + 8 = f.mcData + (AmmOff.quotesBase + 8) by
      rw [tail.context]
      change f.mcData + 16 + 0 * 16 + 8 = f.mcData + (16 + 8)
      rw [UInt64.zero_mul, u64_add_0, UInt64.add_assoc],
      rd64 tail.frame hCtxSpan (show (AmmOff.quotesBase + 8).toNat + 8 ≤ AmmOff.size.toNat by decide)]
    exact mcRet.2.2.2.2
  have hLeg : validateMatcherLeg (tail.offer.mcData + 16 + 0 * 16) tail.offer.maxQty
      tail.offer.limitPrice (if offerTakerBuys tail.offer.mode tail.offer.takerIsLong then 1 else 0)
      tail.sLoop = .ok (px, fq) tail.sLoop := by
    have hG := validateMatcherLeg_general (mcData := tail.offer.mcData) (i := 0)
      (maxQty := tail.offer.maxQty) (limitPrice := tail.offer.limitPrice)
      (mode := tail.offer.mode) (takerIsLong := tail.offer.takerIsLong) (s := tail.sLoop)
      (pxLoop.symm ▸ ⟨hQuoteOk.1, hQuoteOk.2.1⟩) (fqLoop.symm ▸ ⟨hQuoteOk.2.2.1, hQuoteOk.2.2.2.1⟩)
      (pxLoop.symm ▸ hMode.symm ▸ hQuoteOk.2.2.2.2)
    simpa only [pxLoop, fqLoop] using hG
  obtain ⟨t1, hCore, hCoreMem, hBel, _, _, hOut, hSibL, hSibS⟩ :=
    dispatchOfferCore_settled_exists (Or.inl rfl) (hMode ▸ tail.quad) H
  have hKDone : t1.readU64 (f.ctxBuf + 24) = 1 :=
    (read_ctx_k_preserved tail.quad (Nat.le_trans tail.stackLe tail.ctxAbove) tail.ctxHi
      (Nat.le_trans tail.argsBound tail.ctxAbove) tail.write (hMode.symm ▸ hBel)).trans
      ((matcherOfferRead_k tail.read).trans tail.count)
  have hLoop : settleMatcherOffersLoop f.dData f.takerData f.lpData f.ctxBuf 0 tail.sLoop = .ok () t1 :=
    settleMatcherOffersLoop_step (i := 0) (tail.count.symm ▸ by decide) (tail.count.symm ▸ by decide)
      tail.read tail.modeOk hLeg tail.write (hMode.symm ▸ hCore) (settleMatcherOffersLoop_done (k := 1) hKDone)
  have hHandler : handleTradeWithMatcher input s = .ok () t1 := by
    rw [handleTradeWithMatcher_factor]
    exact bind_step front (bind_step syscall (bind_step (guard (by decide))
      (bind_step hHdr (bind_step tail.setup hLoop))))
  have hDisp : Core.dispatch input s = .ok () t1 := by
    rw [TypedChainComposition.dispatch_eq_route parse len, opcode]
    exact hHandler
  have hWrFacts := matcherOfferWrite_facts_general (bound := STACK_MEM_HI.toNat)
    (Nat.le_trans tail.argsBound (Nat.le_trans tail.ctxAbove (by
      have := tail.ctxHi
      omega)))
    (Nat.le_refl _) tail.write
  have hMemNorm : MemStackOr tail.sCore t1
      (QuadWall f.dData (AccountView.dataPtr tail.offer.mkt) f.takerData f.lpData) := by
    rcases hSide with h1 | h0
    · simpa only [offerLongPfl, offerShortPfl,
        show offerTakerBuys 1 tail.offer.takerIsLong = false from (congrArg (offerTakerBuys 1) h1).trans rfl,
        Bool.false_eq_true, ↓reduceIte] using hCoreMem
    · have hSw : MemStackOr tail.sCore t1
          (QuadWall f.dData (AccountView.dataPtr tail.offer.mkt) f.lpData f.takerData) := by
        simpa only [offerLongPfl, offerShortPfl,
          show offerTakerBuys 1 tail.offer.takerIsLong = true from h0 ▸ rfl, ↓reduceIte] using hCoreMem
      exact hSw.weaken fun _ hx => by
        rcases hx with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h))
  have hSibT : ∀ j : UInt64, j.toNat < 8 →
      j ≠ (if tail.offer.takerIsLong = 1 then H.slotL else H.slotS) →
      Leg.read t1 (legPtrAt f.takerData j) = Leg.read tail.sCore (legPtrAt f.takerData j) := by
    rcases hSide with h1 | h0
    · simp only [h1, ↓reduceIte]
      simpa only [offerLongPfl,
        show offerTakerBuys 1 tail.offer.takerIsLong = false from (congrArg (offerTakerBuys 1) h1).trans rfl,
        Bool.false_eq_true, ↓reduceIte] using hSibL
    · simp only [h0, show (0 : UInt8) ≠ 1 by decide, ↓reduceIte]
      simpa only [offerShortPfl, show offerTakerBuys 1 tail.offer.takerIsLong = true from h0 ▸ rfl,
        ↓reduceIte] using hSibS
  exact ⟨t1, hHandler, hDisp, (entry_ok_iff .percolator).mpr hDisp,
    fun x hx => hWrFacts.1 x (fun h => h.elim (fun hlt => (not_or.mp hx).1 hlt) False.elim),
    hMemNorm, hOut, H.argsRead.2.2.1.symm.trans hWrFacts.2.2.2.2.2.2.1,
    H.argsRead.2.2.2.1.symm.trans hWrFacts.2.2.2.2.2.2.2.1, hSibT⟩

#print axioms op23_dispatch_both_sides
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerFrontedOp23Core."

end Percolator.Verify.AbstractWinnerFrontedOp23Core
