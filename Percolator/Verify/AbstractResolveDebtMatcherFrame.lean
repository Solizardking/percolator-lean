import Percolator.Verify.AbstractResolveDebtMatcherRun

/-!
# Op 23 (`tradeWithMatcher`): account frame of the committed transaction (Issue #171)

Read-back and frame facts of the committed Op 23 transaction (step-free statement and proof of the
former `AbstractResolveDebtT4C`).
-/

namespace Percolator.Verify.AbstractResolveDebtMatcherFrame

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.FrameAuto LeanSVM.Verify.AgaveAuto
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition AbstractTradeWire3 AbstractMarketSumsT1 AbstractMarketSumsT3
open AbstractMarketSumsT4 TypedChainSums AbstractMarketSumsTransport TxCommitFrame Classical
open AbstractResolveDebtBase AbstractResolveDebtMatcherPre AbstractResolveDebtMatcherRun

/-- The key of the `j`-th market slot of an Op 23 transaction. -/
def op23Kf {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix w.progId metas.length) (j : Nat) : Pubkey :=
  if h : 6 + j < metas.length then b.key ⟨6 + j, h⟩ else w.dexKey

/-- The set of account keys an Op 23 transaction may write. -/
def op23Dirty {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix w.progId metas.length) (k : Nat) (hMLen : 6 + k ≤ metas.length) :
    Pubkey → Prop :=
  fun x => x = b.key ⟨5, by omega⟩ ∨ x = b.key ⟨0, by omega⟩ ∨
    x = b.key ⟨1, by omega⟩ ∨ x = b.key ⟨3, by omega⟩ ∨ x ∈ (List.range k).map (op23Kf b)

/-- Read-back and frame facts of the committed Op 23 transaction. -/
structure Op23FrameOut {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (b : TxSlotBundle c metas signers ix w.progId metas.length)
    (p : Op23DebtPre b sPost) where
  fr : CreditFrame c (commitTx c metas signers sPost) (op23Dirty b p.k8.toUInt64.toNat p.hMLen)
  rd : SlotReadback b sPost ⟨0, Nat.lt_of_lt_of_le (by decide) (Nat.le_trans (Nat.le_add_right 6 _) p.hMLen)⟩
  rt : SlotReadback b sPost ⟨1, Nat.lt_of_lt_of_le (by decide) (Nat.le_trans (Nat.le_add_right 6 _) p.hMLen)⟩
  rl : SlotReadback b sPost ⟨3, Nat.lt_of_lt_of_le (by decide) (Nat.le_trans (Nat.le_add_right 6 _) p.hMLen)⟩
  rm : ∀ j (hj : j < p.k8.toUInt64.toNat),
    SlotReadback b sPost ⟨6 + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj 6) p.hMLen⟩
  hPostD : ((commitTx c metas signers sPost).acctOrEmpty
    (b.key ⟨0, Nat.lt_of_lt_of_le (by decide) (Nat.le_trans (Nat.le_add_right 6 _) p.hMLen)⟩)).data.size =
    Dex.size.toNat
  hPostT : IsPflAcct w.progId ((commitTx c metas signers sPost).acctOrEmpty
    (b.key ⟨1, Nat.lt_of_lt_of_le (by decide) (Nat.le_trans (Nat.le_add_right 6 _) p.hMLen)⟩))
  hPostL : IsPflAcct w.progId ((commitTx c metas signers sPost).acctOrEmpty
    (b.key ⟨3, Nat.lt_of_lt_of_le (by decide) (Nat.le_trans (Nat.le_add_right 6 _) p.hMLen)⟩))
  hPostM : ∀ j (hj : j < p.k8.toUInt64.toNat),
    IsMktAcct w.progId ((commitTx c metas signers sPost).acctOrEmpty
      (b.key ⟨6 + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj 6) p.hMLen⟩))
  hNotSlot5Post : ∀ a', (commitTx c metas signers sPost).accts
      (b.key ⟨5, Nat.lt_of_lt_of_le (by decide) (Nat.le_trans (Nat.le_add_right 6 _) p.hMLen)⟩) = some a' →
    ¬ IsMktAcct w.progId a' ∧ ¬ IsRetiredAcct w.progId a' ∧ ¬ IsPflAcct w.progId a'

/-- The committed Op 23 transaction satisfies `Op23FrameOut`. -/
theorem op23_post_frame {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (b : TxSlotBundle c metas signers ix w.progId metas.length)
    (p : Op23DebtPre b sPost)
    (hMktPreEq : ∀ j (hj : j < p.k8.toUInt64.toNat),
      Market.read p.settlePre (b.dataPtr (6 + j)) =
        mktOf (b.acct ⟨6 + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj 6) p.hMLen⟩)) :
    Nonempty (Op23FrameOut b p) := by
  have hMLen := p.hMLen
  have h5Ge := p.h5Ge
  have h5NW := p.h5NW
  have hMcSz := p.hMcSz
  have hArgsCtx := p.hArgsCtx
  have hCtxMkt := p.hCtxMkt
  have hMktHi := p.hMktHi
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h5DP : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 := dataPtr_toNat_of_lt (by omega)
  let k := p.k8.toUInt64.toNat
  let post := commitTx c metas signers sPost
  obtain ⟨-, hTakerOut, hLpOut, hMktsOut, hLoopMem, -, -⟩ :=
    settleMatcherOffersLoop_spec_full b (i := 0) (k := p.k8.toUInt64) (s := p.settlePre)
      (Nat.zero_le _) p.hk8 hMLen hArgsCtx hCtxMkt hMktHi
      (show (8 - 0) * 3368 ≤ _ by
        have := p.hSettleSpLo
        omega) p.hSettleSpHi
      p.hSettleC1 p.hSettleC3 p.hSettleC4 p.dex p.taker p.lp p.mkts (fun j _ => p.hSettleMktArr j) p.hTail
  have hLoopStack := MemBelowBoundOr.to_memStackOr (by omega) hLoopMem
  have hMcEnd (x : Ptr) (hx : inSpanNat (b.dataPtr 5) (16 + k * 16) x) :
      sPost.mem x = p.afterCpi.mem x :=
    (cleanSlotData _ (hLoopStack.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) p.hNd5
      (by simp +arith) hMcSz hx).trans
        (p.hSettleStack x (not_or_intro (Nat.not_lt.mpr (Nat.le_trans (by omega) hx.1)) id))
  have same {j : Fin metas.length} {size : UInt64} {magic : UInt32} (o : Owned b j size magic) (hne : j.val ≠ 5) :
      AccMemUnchanged b.sPre p.settlePre (b.dataPtr j.val) size :=
    fun _ hx => (cleanSlotData _ p.hSettleMemPre o.nd (by simpa using hne) o.fits hx).symm
  have hSlot5Magic : ∀ a', post.accts (b.key ⟨5, by omega⟩) = some a' →
      a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET := by
    refine fun a' hCommit5 => (Nat.lt_or_ge _ 4).imp id fun hGe4 => ?_
    have byte (off : Nat) (lt : off < 4) := commitTx_slot_readU8 c metas signers sPost (j := 5) (by omega) rfl
      (b.hNonDup ⟨5, by omega⟩ p.hNd5) p.hWr5 hCommit5 off (by omega)
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have valid : SpanValid (b.dataPtr 5) 4 := ⟨by omega, by omega⟩
    have hMem4 : ∀ off : Nat, off < (4 : UInt64).toNat →
        byteArrayRead a'.data off = p.afterCpi.mem (b.dataPtr 5 + UInt64.ofNat off) := fun off lt => by
      have at_ := u64_add_ofNat_toNat_noWrap (a := b.dataPtr 5) (k := off) (by omega)
      exact (byte off lt).trans (hMcEnd (b.dataPtr 5 + UInt64.ofNat off) ⟨by omega, by omega⟩)
    exact (rb_u32_of_mem (ba := a'.data) (s := p.afterCpi) (p := b.dataPtr 5) (sz := 4) (off := 0)
      hMem4 valid (by decide)).trans p.hMag
  have hkf (j : Nat) (hj : j < k) : op23Kf b j = b.key ⟨6 + j, by omega⟩ := by
    simp only [op23Kf, show 6 + j < metas.length by omega, dite_true]
  have memAll : MemStackOr b.sPre sPost (fun x => b.inDirtySlots [5] x ∨
      b.inDirtyDataSlots (0 :: 1 :: 3 :: (List.range k).map (6 + ·)) x) :=
    p.hSettleMemPre.trans_union hLoopStack
  have hdr {i : Fin metas.length} {sz : UInt64} {magic : UInt32} (o : Owned b i sz magic) (ne : i.val ≠ 5) :
      AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88 :=
    hdr_unchanged_of_memStackOr_dirtyDataSlots b memAll o.nd (by simpa using ne)
  have fr := AbstractMarketSumsTransport.avoid_frame b.hB memAll (SlotsAvoid.union
    (SlotsAvoid.of_dirtySlots (b := b) (dirty := op23Dirty b k hMLen) (slots := [5]) fun i hi =>
      Or.inl (congrArg b.key (Fin.ext (List.mem_singleton.mp hi))))
    (SlotsAvoid.of_dirtyDataSlots (b := b) (dirty := op23Dirty b k hMLen)
      (slots := 0 :: 1 :: 3 :: (List.range k).map (6 + ·)) fun i hi => by
      simp only [List.mem_cons, List.mem_map, List.mem_range] at hi
      rcases hi with e | e | e | ⟨j, hj, e⟩
      · exact Or.inr (Or.inl (congrArg b.key (Fin.ext e)))
      · exact Or.inr (Or.inr (Or.inl (congrArg b.key (Fin.ext e))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg b.key (Fin.ext e)))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, ?_⟩))))
        rw [hkf j hj]
        exact congrArg b.key (Fin.ext e)))
  have rd := (readback_of_header (b := b) ⟨p.dex.nd, p.dex.wr⟩ (hdr p.dex (by simp))).1
  have rt := (readback_of_header (b := b) ⟨p.taker.nd, p.taker.wr⟩ (hdr p.taker (by simp))).1
  have rl := (readback_of_header (b := b) ⟨p.lp.nd, p.lp.wr⟩ (hdr p.lp (by simp))).1
  have rm (j : Nat) (hj : j < k) :=
    (readback_of_header (b := b) ⟨(p.mkts j hj).nd, (p.mkts j hj).wr⟩ (hdr (p.mkts j hj) (by simp +arith))).1
  have mkPostPfl (idx : Fin metas.length) (o : Owned b idx PflOff.size MAGIC_PORTFOLIO) (hne : idx.val ≠ 5)
      (rb : SlotReadback b sPost idx)
      (hMagOut : (PortfolioHeader.read sPost (b.dataPtr idx.val)).magic =
        (PortfolioHeader.read p.settlePre (b.dataPtr idx.val)).magic) :
      IsPflAcct w.progId (post.acctOrEmpty (b.key idx)) := by
    refine ⟨rb.owner_eq.trans o.is.1, rb.data_size_eq.trans o.is.2.1, ?_⟩
    have hFits : PortfolioHeader.size.toNat ≤ (b.acct idx).data.size := Nat.le_trans (by decide) o.fits
    have hRd := rb.readStruct (svm_codec PortfolioHeader) hFits
    have hPre : PortfolioHeader.read b.sPre (b.dataPtr idx.val) = pflOf (b.acct idx) :=
      TxBuilderAuto.readStruct b o.nd (svm_codec PortfolioHeader) hFits
    have hLeSz : PortfolioHeader.size.toNat ≤ PflOff.size.toNat := by decide
    have hV : SpanValid (b.dataPtr idx.val) PortfolioHeader.size :=
      ⟨(owned_valid o).1, Nat.le_trans (Nat.add_le_add_left hLeSz _) (owned_valid o).2⟩
    have hS0 := PortfolioHeader.read_eq_of_mem_agree hV fun x hx => same o hne x
      ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left hLeSz _)⟩
    have hMag : (PortfolioHeader.read sPost (b.dataPtr idx.val)).magic = MAGIC_PORTFOLIO := by
      rw [hMagOut, hS0]
      change (PortfolioHeader.read b.sPre (b.dataPtr idx.val)).magic = MAGIC_PORTFOLIO
      rw [hPre]
      exact o.is.2.2
    simpa only [pflOf, PortfolioHeader.readBytes] using (congrArg PortfolioHeader.magic hRd).trans hMag
  refine ⟨⟨fr, rd, rt, rl, rm, rd.data_size_eq.trans p.dex.is.2.1,
    mkPostPfl ⟨1, by omega⟩ p.taker (by simp) rt hTakerOut.1,
    mkPostPfl ⟨3, by omega⟩ p.lp (by simp) rl hLpOut.1, fun j hj => ?_, fun a' ha' => ?_⟩⟩
  · refine ⟨(rm j hj).owner_eq.trans (p.mkts j hj).is.1, (rm j hj).data_size_eq.trans (p.mkts j hj).is.2.1, ?_⟩
    have hRd := (rm j hj).readStruct (svm_codec Market) (p.mkts j hj).fits
    have hMag : (Market.read sPost (b.dataPtr (6 + j))).magic = MAGIC_MARKET := by
      rw [(hMktsOut j hj).1, hMktPreEq j hj]
      exact (p.mkts j hj).is.2.2
    simpa only [mktOf, Market.readBytes] using (congrArg Market.magic hRd).trans hMag
  · rcases hSlot5Magic a' ha' with hSm | hMg
    · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have hS := h.2.1
        change a'.data.size = Market.size.toNat at hS
        have : 4 ≤ Market.size.toNat := by decide
        omega
      · exact absurd h.2.1 (by omega)
      · have hS := h.2.1
        change a'.data.size = portfolioLayout.totalSize.toNat at hS
        have : 4 ≤ portfolioLayout.totalSize.toNat := by decide
        omega
    · exact ⟨fun h => (by decide : MAGIC_MRET ≠ MAGIC_MARKET) (hMg.symm.trans h.2.2),
        fun h => (by decide : MAGIC_MRET ≠ MAGIC_CLOSED) (hMg.symm.trans h.2.2),
        fun h => (by decide : MAGIC_MRET ≠ MAGIC_PORTFOLIO) (hMg.symm.trans h.2.2)⟩

end Percolator.Verify.AbstractResolveDebtMatcherFrame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtMatcherFrame."
