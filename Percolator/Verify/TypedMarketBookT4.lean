import Percolator.Verify.TypedMarketBookT4Prefix

/-! Op 23 (`tradeWithMatcher`) preserves `MarketBookInv` and `nextMarketId` (Issue #146). -/

namespace Percolator.Verify.TypedMarketBookT4

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ChainLegSum LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.FrameAuto LeanSVM.Verify.AgaveAuto
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition TypedTradeWire3 TypedMarketSumsT1 TypedMarketSumsT3
open TypedMarketSumsT4 TypedChainSums TypedMarketSumsTransport TxCommitFrame CpiInvokeAuto Classical
open TypedMarketBookBase TypedMarketBookTwoPfl TypedMarketBookT4Loop TypedMarketBookT4Commit

open TypedMarketBookT4Prefix

private theorem keyPtr_pres_slot5 {c metas signers ix progId}
    {b : TxSlotBundle c metas signers ix progId metas.length} {s : SvmState}
    (hMem : MemStackOr b.sPre s (b.inDirtySlots [5])) {idx : Nat} {slot : Fin metas.length}
    (hEq : slot.val = idx) (hNd : b.nonDup slot = true) (hNe5 : slot.val ≠ 5) :
    readPubkey s (AccountView.keyPtr (b.slotPtr idx)) = b.key slot := by
  subst hEq
  have hVal := b.keyPtr_spanValid hNd
  have hInfo := b.slot_info hNd
  have hKp := keyPtr_toNat_of_lt (a := b.slotPtr slot.val) (by omega)
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hEqRd : readPubkey s (AccountView.keyPtr (b.slotPtr slot.val)) =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr slot.val)) := by
    refine readPubkey_eq_of_memEqRange (Nat.le_of_lt hVal.2) fun x hx => ?_
    simp only [inSpan, UInt64.reduceToNat] at hx
    refine hMem x (not_or.mpr ⟨Nat.not_lt.mpr (by omega), fun hHit => ?_⟩)
    obtain ⟨r, hrMem, hrNd, hrIn⟩ := hHit
    have hr5 : r.val = 5 := List.mem_singleton.mp hrMem
    have hneR : r ≠ slot := fun h => hNe5 (by rw [← h, hr5])
    have hR := b.slot_info hrNd
    rcases serializeTx_nonDup_disj_slots c metas signers ix progId b.hB
        (Nat.lt_of_lt_of_le slot.isLt b.hLen) (Nat.lt_of_lt_of_le r.isLt b.hLen)
        (fun he => hneR (Fin.ext he.symm)) (b.hNonDup slot hNd) (b.hNonDup r hrNd) with h | h
    · change (b.slotPtr slot.val).toNat + 88 + (b.acct slot).data.size +
        ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr r.val).toNat at h
      unfold inSlotFull inSpanNat at hrIn
      omega
    · change (b.slotPtr r.val).toNat + 88 + (b.acct r).data.size +
        ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr slot.val).toNat at h
      unfold inSlotFull inSpanNat at hrIn
      omega
  exact hEqRd.trans (b.lift_read_keyPtr hNd)

private theorem same_mkt_of_slot5 {c metas signers ix progId}
    {b : TxSlotBundle c metas signers ix progId metas.length} {s : SvmState}
    (hMem : MemStackOr b.sPre s (b.inDirtySlots [5])) {idx : Nat} {slot : Fin metas.length}
    (hEq : slot.val = idx) (o : Owned b slot Market.size MAGIC_MARKET) (hNe5 : slot.val ≠ 5) :
    Market.read s (b.dataPtr idx) = Market.read b.sPre (b.dataPtr idx) := by
  subst hEq
  have ov := owned_valid o
  have sm : AccMemUnchanged b.sPre s (b.dataPtr slot.val) Market.size :=
    fun _ hx => (cleanSlotData b hMem o.nd (by simpa using hNe5) o.fits hx).symm
  exact Market.read_eq_of_mem_agree ov sm

private theorem same_pfl_of_slot5 {c metas signers ix progId}
    {b : TxSlotBundle c metas signers ix progId metas.length} {s : SvmState}
    (hMem : MemStackOr b.sPre s (b.inDirtySlots [5])) {idx : Nat} {slot : Fin metas.length}
    (hEq : slot.val = idx) (o : Owned b slot PflOff.size MAGIC_PORTFOLIO) (hNe5 : slot.val ≠ 5) :
    PortfolioHeader.read s (b.dataPtr idx) = PortfolioHeader.read b.sPre (b.dataPtr idx) ∧
    ∀ u : UInt64, u.toNat < 8 →
      Leg.read s (legPtrAt (b.dataPtr idx) u) = Leg.read b.sPre (legPtrAt (b.dataPtr idx) u) := by
  subst hEq
  have ov := owned_valid o
  have ov1 := ov.1
  have ov2 := ov.2
  have sm : AccMemUnchanged b.sPre s (b.dataPtr slot.val) PflOff.size :=
    fun _ hx => (cleanSlotData b hMem o.nd (by simpa using hNe5) o.fits hx).symm
  have hSzH : PortfolioHeader.size.toNat ≤ PflOff.size.toNat := by decide
  have hHdr : PortfolioHeader.read s (b.dataPtr slot.val) = PortfolioHeader.read b.sPre (b.dataPtr slot.val) :=
    PortfolioHeader.read_eq_of_mem_agree ⟨ov1, by omega⟩ fun x hx => by
      simp only [inSpan] at hx
      exact sm x ⟨hx.1, by omega⟩
  refine ⟨hHdr, fun u hu => ?_⟩
  have h3 : PortfolioHeader.size.toNat < 1000 := by decide
  have h4 : Leg.size.toNat < 1000 := by decide
  have hLim : PortfolioHeader.size.toNat + 8 * Leg.size.toNat ≤ PflOff.size.toNat := by decide
  have hMulLe : u.toNat * Leg.size.toNat ≤ 7 * Leg.size.toNat := Nat.mul_le_mul_right _ (by omega)
  have hMul : (u * Leg.size).toNat = u.toNat * Leg.size.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  have hAdd1 : (b.dataPtr slot.val + PortfolioHeader.size).toNat =
      (b.dataPtr slot.val).toNat + PortfolioHeader.size.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hBase : (legPtrAt (b.dataPtr slot.val) u).toNat =
      (b.dataPtr slot.val).toNat + PortfolioHeader.size.toNat + u.toNat * Leg.size.toNat := by
    unfold legPtrAt slotAddr
    rw [UInt64.toNat_add, hAdd1, hMul, Nat.mod_eq_of_lt (by omega)]
  refine Leg.read_eq_of_mem_agree ⟨by omega, by omega⟩ fun x hx => by
    simp only [inSpan] at hx
    exact sm x ⟨by omega, by omega⟩

private theorem pflPres_of_pre_eq {s0 s1 s2 : SvmState} {p : Ptr}
    (hHdr : PortfolioHeader.read s1 p = PortfolioHeader.read s0 p)
    (hLeg : ∀ u : UInt64, u.toNat < 8 → Leg.read s1 (legPtrAt p u) = Leg.read s0 (legPtrAt p u))
    (h : PflPres s1 s2 p) : PflPres s0 s2 p := by
  refine ⟨h.1.trans (congrArg PortfolioHeader.magic hHdr),
    h.2.1.trans (congrArg PortfolioHeader.dex hHdr), fun hEx => h.2.2 ?_⟩
  unfold PflExact activeLockedSum at hEx ⊢
  rw [hHdr]
  have hMap : ((List.range 8).map fun j =>
      let L := Leg.read s1 (legPtrAt p (UInt64.ofNat j))
      if L.active = 0 then 0 else L.lockedMm.toNat) =
    ((List.range 8).map fun j =>
      let L := Leg.read s0 (legPtrAt p (UInt64.ofNat j))
      if L.active = 0 then 0 else L.lockedMm.toNat) :=
    List.map_congr_left fun j hj => by
      have hj' : j < 8 := List.mem_range.mp hj
      have hu : (UInt64.ofNat j).toNat < 8 := by
        rw [show (UInt64.ofNat j).toNat = j % 2 ^ 64 from rfl, Nat.mod_eq_of_lt (by omega)]
        exact hj'
      dsimp only
      rw [hLeg (UInt64.ofNat j) hu]
  rw [hMap]
  exact hEx

private theorem op23_settle_and_commit_book {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (b : TxSlotBundle c metas signers ix w.progId metas.length) (inv : w.Inv c)
    (hBook : MarketBookInv w.progId w.dexKey c) (p : Op23PreBook b sPost) :
    MarketBookInv w.progId w.dexKey (commitTx c metas signers sPost) ∧
    (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)).nextMarketId =
      (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId := by
  have hMLen := p.hMLen
  have h5Ge := p.h5Ge
  have h5NW := p.h5NW
  have hMcSz := p.hMcSz
  have hArgsCtx := p.hArgsCtx
  have hCtxMkt := p.hCtxMkt
  have hMktHi := p.hMktHi
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h5DP : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 := dataPtr_toNat_of_lt (by omega)
  obtain ⟨-, hLpOut, hRpOut, hMktsOut, hLoopMem, -, -⟩ :=
    settleMatcherOffersLoop_spec_full b (i := 0) (k := p.k8.toUInt64) (s := p.settlePre)
      (Nat.zero_le _) p.hk8 hMLen hArgsCtx hCtxMkt hMktHi
      (show (8 - 0) * 3368 ≤ _ by simpa using p.hSettleSpLo) p.hSettleSpHi
      p.hSettleC1 p.hSettleC3 p.hSettleC4 p.dex p.taker p.lp p.mkts (fun j _ => p.hSettleMktArr j) p.hTail
  have hLoopStack := MemBelowBoundOr.to_memStackOr (by omega) hLoopMem
  have hMcEnd (x : Ptr) (hx : inSpanNat (b.dataPtr 5) (16 + p.k8.toUInt64.toNat * 16) x) :
      sPost.mem x = p.afterCpi.mem x :=
    (cleanSlotData _ (hLoopStack.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) p.hNd5
      (by simp +arith) hMcSz hx).trans
        (p.hSettleStack x (not_or_intro (Nat.not_lt.mpr (Nat.le_trans (by omega) hx.1)) id))
  have same {j : Fin metas.length} {size : UInt64} {magic : UInt32} (o : Owned b j size magic) (hne : j.val ≠ 5) :
      AccMemUnchanged b.sPre p.settlePre (b.dataPtr j.val) size :=
    fun _ hx => (cleanSlotData _ p.hSettleMemPre o.nd (by simpa using hne) o.fits hx).symm
  have hDPreEq := Dex.read_eq_of_mem_agree (owned_valid p.dex) (same p.dex (show 0 ≠ 5 by decide))
  have sameM (j : Nat) (hj : j < p.k8.toUInt64.toNat) :
      Market.read p.settlePre (b.dataPtr (6 + j)) = Market.read b.sPre (b.dataPtr (6 + j)) :=
    same_mkt_of_slot5 p.hSettleMemPre rfl (p.mkts j hj) (show 6 + j ≠ 5 by omega)
  have ⟨sameL, sameLegL⟩ := same_pfl_of_slot5 p.hSettleMemPre rfl p.taker (show 1 ≠ 5 by decide)
  have ⟨sameR, sameLegR⟩ := same_pfl_of_slot5 p.hSettleMemPre rfl p.lp (show 3 ≠ 5 by decide)
  have hKeyRd (j : Nat) (hj : j < p.k8.toUInt64.toNat) (_ : (0 : UInt64).toNat ≤ j) :
      readPubkey p.settlePre (AccountView.keyPtr (b.slotPtr (6 + j))) = b.key ⟨6 + j, by omega⟩ :=
    keyPtr_pres_slot5 p.hSettleMemPre rfl (p.mkts j hj).nd (show 6 + j ≠ 5 by omega)
  have hSlot5Magic : ∀ a', (commitTx c metas signers sPost).accts (b.key ⟨5, by omega⟩) = some a' →
      a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET := by
    refine fun a' hCommit5 => (Nat.lt_or_ge _ 4).imp id fun hGe4 => ?_
    have byte (off : Nat) (lt : off < 4) := commitTx_slot_readU8 c metas signers sPost (j := 5) (by omega) rfl
      (b.hNonDup ⟨5, by omega⟩ p.hNd5) p.hWr5 hCommit5 off (by omega)
    have four : (4 : UInt64).toNat = 4 := rfl
    have valid : SpanValid (b.dataPtr 5) 4 := ⟨by omega, by omega⟩
    have hMem4 : ∀ off : Nat, off < (4 : UInt64).toNat →
        byteArrayRead a'.data off = p.afterCpi.mem (b.dataPtr 5 + UInt64.ofNat off) := fun off lt => by
      have at_ := u64_add_ofNat_toNat_noWrap (a := b.dataPtr 5) (k := off) (by omega)
      exact (byte off lt).trans (hMcEnd (b.dataPtr 5 + UInt64.ofNat off) ⟨by omega, by omega⟩)
    exact (rb_u32_of_mem (ba := a'.data) (s := p.afterCpi) (p := b.dataPtr 5) (sz := 4) (off := 0)
      hMem4 valid (by decide)).trans p.hMag
  have R0 := settleBookRel b (i := 0) (k := p.k8.toUInt64) (s := p.settlePre)
    (Nat.zero_le _) p.hk8 hMLen hArgsCtx hCtxMkt hMktHi
    (show (8 - 0) * 3368 ≤ _ by simpa using p.hSettleSpLo) p.hSettleSpHi
    p.hSettleC1 p.hSettleC3 p.hSettleC4 p.dex p.taker p.lp p.mkts (fun j _ => p.hSettleMktArr j) hKeyRd p.hTail
  have R := multi_of_pre_eq hDPreEq sameM sameLegL sameLegR R0
  exact mb_commit_multi b p.k8.toUInt64.toNat hMLen p.dex p.taker p.lp p.mkts inv hBook
    (p.hSettleMemPre.trans_union hLoopStack) p.own5 hSlot5Magic p.hLink p.hLinkL p.hLinkR
    (fun j hj => sameM j hj ▸ hMktsOut j hj)
    (pflPres_of_pre_eq sameL sameLegL hLpOut) (pflPres_of_pre_eq sameR sameLegR hRpOut) R

/-- Op 23 (`tradeWithMatcher`) preserves `MarketBookInv` and `nextMarketId`. -/
theorem tradeWithMatcher_preserves_marketBookInv (w : TypedWorld)
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sPost : SvmState} {hCpi : VerifyCpiHandler} (inv : w.Inv c)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (hBook : MarketBookInv w.progId w.dexKey c)
    (run : LiveOp.tradeWithMatcher.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) =
      .ok () sPost) :
    MarketBookInv w.progId w.dexKey (commitTx c metas signers sPost) ∧
    (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)).nextMarketId =
      (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId :=
  (op23_prefix_to_settle_book w hB hPol run).elim (op23_settle_and_commit_book (fullBundle hB w.progId) inv hBook)

#print axioms tradeWithMatcher_preserves_marketBookInv

end Percolator.Verify.TypedMarketBookT4

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookT4."
