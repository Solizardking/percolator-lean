import Percolator.Verify.TypedCoreLiveFrameVault
import Percolator.Verify.TypedCoreMatcherHelpers
import Percolator.Verify.TypedCoreMatcherSettleMid

/-!
Account-data framing for initialized foreign accounts and `Market.marketId` preservation on live
markets for `handleTradeWithMatcher` (Core LiveOp `.tradeWithMatcher`).
Proves BOTH:
1. Unconditional `marketId` preservation on every live market (slot 5 is never owned by `pid`).
2. Foreign account `owner`/`data` preservation whenever EITHER `MatcherPreservesModule a.owner hCpi`
   holds (zero post-state hypothesis) OR the post-commit account has `4 ≤ a'.data.size` and
   `byteArrayReadU32 a'.data 0 ≠ MAGIC_MRET` (zero `MatcherPreservesModule` hypothesis).
-/
namespace Percolator.Verify.TypedCoreLiveFrameMatcher
open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Verify.AgaveAuto LeanSVM.Verify.MathSpecs
open LeanSVM.CPI CpiInvokeAuto Percolator Percolator.Core Percolator.Core.Kernels
open Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedInsuranceSpecs Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedCoreLiveOpsDischarge.FinancialTrade
open Percolator.Verify.TypedCoreMarketIdKernels Percolator.Verify.TypedCoreLiveFrameVault
open Percolator.Verify.TypedCoreMatcherHelpers Percolator.Verify.TypedCoreMatcherSettleMid
private theorem slot5_magic_of_commit {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c metas sg ix pid metas.length)
    {afterCpi sPost : SvmState} {idx : Fin metas.length} (hNd : b.nonDup idx = true)
    (hWr : metaIsWritable metas (b.key idx) = true)
    (hMag : (MatcherRetHeader.read afterCpi (b.dataPtr idx.val)).magic = MAGIC_MRET)
    (hAgree : ∀ j : Nat, j < 4 → sPost.mem (b.dataPtr idx.val + UInt64.ofNat j) =
      afterCpi.mem (b.dataPtr idx.val + UInt64.ofNat j))
    {a' : ChainAcct} (ha' : (commitTx c metas sg sPost).accts (b.key idx) = some a')
    (hSz : 4 ≤ a'.data.size) : byteArrayReadU32 a'.data 0 = MAGIC_MRET := by
  have hCommit := commitTx_writable_at_slot c metas sg sPost hWr idx.isLt rfl (b.hNonDup idx hNd)
  obtain rfl := Option.some.inj (ha'.symm.trans hCommit)
  have hLen : 4 ≤ (sPost.readU64 (b.slotPtr idx.val + ABI.accDataLenOffset)).toNat := by
    rwa [readChainAcctFromSlot_size] at hSz
  have hb (j : Nat) (hj : j < 4) :
      byteArrayRead (readChainAcctFromSlot sPost (b.key idx) (b.slotPtr idx.val) (b.acct idx).executable).data j =
        afterCpi.mem (b.dataPtr idx.val + UInt64.ofNat j) :=
    (readChainAcctFromSlot_byte sPost (b.key idx) (b.slotPtr idx.val) (b.acct idx).executable j
      (by omega)).trans (hAgree j hj)
  have hM : afterCpi.readU32 (b.dataPtr idx.val) = MAGIC_MRET := by
    simpa only [MatcherRetHeader.read, UInt64.add_zero] using hMag
  change byteArrayReadU32
    (readChainAcctFromSlot sPost (b.key idx) (b.slotPtr idx.val) (b.acct idx).executable).data 0 = MAGIC_MRET
  unfold byteArrayReadU32
  rw [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
  change (afterCpi.mem (b.dataPtr idx.val + 0)).toUInt32 |||
    (afterCpi.mem (b.dataPtr idx.val + 1)).toUInt32 <<< 8 |||
    (afterCpi.mem (b.dataPtr idx.val + 2)).toUInt32 <<< 16 |||
    (afterCpi.mem (b.dataPtr idx.val + 3)).toUInt32 <<< 24 = MAGIC_MRET
  rw [UInt64.add_zero]
  exact hM
/-- Unified framing theorem for `handleTradeWithMatcher`: preserves every live market's `marketId`
unconditionally, and preserves every non-`pid` account whenever EITHER `MatcherPreservesModule`
holds for its owner OR its post-commit magic differs from `MAGIC_MRET`. -/
theorem tradeWithMatcher_frames_aux {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave pid hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    (∀ k a, c.accts k = some a → a.owner ≠ pid →
      (MatcherPreservesModule a.owner hCpi ∨
        ∃ a', (commitTx c metas sg post).accts k = some a' ∧
          4 ≤ a'.data.size ∧ byteArrayReadU32 a'.data 0 ≠ MAGIC_MRET) →
      ∃ a', (commitTx c metas sg post).accts k = some a' ∧
        a'.owner = a.owner ∧ a'.data = a.data) ∧
    (∀ k m1 m2, c.accts k = some m1 → (commitTx c metas sg post).accts k = some m2 →
      isLiveMktAcct pid m1 → isLiveMktAcct pid m2 →
      byteArrayReadU64 m2.data MktOff.marketId.toNat =
        byteArrayReadU64 m1.data MktOff.marketId.toNat) := by
  obtain ⟨k8, mcAcct, mktArr, reqBuf, ctxBuf, argsBuf, sPrepCpi, afterCpi, settlePre, ctx⟩ :=
    matcher_prefix hB hPol hRun
  let b := fullBundle hB pid
  have hMLen := ctx.hMLen
  let programSlot : Fin metas.length := ⟨4, by omega⟩
  let contextSlot : Fin metas.length := ⟨5, by omega⟩
  have hNotMod (modId : Pubkey) (hM : MatcherPreservesModule modId hCpi) : b.key programSlot ≠ modId := by
    have hSpHi : sPrepCpi.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
      Nat.le_trans ctx.hPrepSpHi (Nat.le_trans (Nat.le_add_right _ _) ctx.hReqFit)
    rcases ctx.hCpiBranch with ⟨h6k, hNdEx, hBr⟩ | hBr
    · rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_three] at hBr
      exact matcherCall_ne_module programSlot contextSlot ⟨6 + k8.toUInt64.toNat, h6k⟩ ⟨3, by omega⟩
        (Or.inr ⟨rfl, ⟨hNdEx, rfl⟩, ctx.lp.nd, rfl⟩) ctx.hNd4 ctx.hNd5 hM ctx.hPrepHdl ctx.hPrepSpLo
        hSpHi ctx.hPrepSpHi ctx.hPrepReq (packedLen_pos ctx.hk8Nat (by decide)) ctx.hPrepMem hBr
    · rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_single] at hBr
      exact matcherCall_ne_module programSlot contextSlot contextSlot contextSlot (Or.inl rfl) ctx.hNd4 ctx.hNd5
        hM ctx.hPrepHdl ctx.hPrepSpLo hSpHi ctx.hPrepSpHi ctx.hPrepReq
        (packedLen_pos ctx.hk8Nat (by decide)) ctx.hPrepMem hBr
  obtain ⟨-, -, -, -, hLoopMem, _, _⟩ := settleMatcherOffersLoop_spec_full b (i := 0) (k := k8.toUInt64)
    (s := settlePre) (Nat.zero_le _) ctx.hk8Nat hMLen ctx.hArgsFit ctx.hCtxMkt ctx.hMktHi ctx.hSpLo
    ctx.hSpHi ctx.hSettleC1 ctx.hSettleC3 ctx.hSettleC4 ctx.dex ctx.taker ctx.lp ctx.mkts
    (fun j _ => ctx.hSettleMktArr j) ctx.hTail
  have hLoopStack := MemBelowBoundOr.to_memStackOr
    (Nat.le_trans ctx.hArgsFit (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans ctx.hCtxMkt (Nat.le_trans (Nat.le_add_right _ _) ctx.hMktHi)))) hLoopMem
  have hMidLoop := settleMid b (i := 0) (k := k8.toUInt64) (s := settlePre) (Nat.zero_le _) ctx.hk8Nat
    hMLen ctx.hArgsFit ctx.hCtxMkt ctx.hMktHi ctx.hSpLo ctx.hSpHi
    ctx.hSettleC1 ctx.hSettleC3 ctx.hSettleC4 ctx.dex ctx.taker ctx.lp ctx.mkts
    (fun j _ => ctx.hSettleMktArr j) ctx.hTail
  have memory := ctx.hSettleMemPre.trans_union hLoopStack
  let D (k : Pubkey) : Prop :=
    k = b.key contextSlot ∨ k = b.key ⟨0, by omega⟩ ∨ k = b.key ⟨1, by omega⟩ ∨
      k = b.key ⟨3, by omega⟩ ∨ ∃ j, ∃ hj : j < k8.toUInt64.toNat, k = b.key ⟨6 + j, by omega⟩
  have ac : AccountFrame c (commitTx c metas sg post) D := by
    apply accountFrame_of_avoid hB rfl memory
    apply SlotsAvoid.union
    · apply SlotsAvoid.of_dirtySlots
      intro i hi
      exact .inl (congrArg b.key (Fin.ext (List.mem_singleton.mp hi)))
    · apply SlotsAvoid.of_dirtyDataSlots
      intro i hi
      simp only [List.mem_cons] at hi
      rcases hi with h | h | h | h
      · exact .inr (.inl (congrArg b.key (Fin.ext h)))
      · exact .inr (.inr (.inl (congrArg b.key (Fin.ext h))))
      · exact .inr (.inr (.inr (.inl (congrArg b.key (Fin.ext h)))))
      · obtain ⟨j, hj, eq⟩ := List.mem_map.mp h
        exact .inr (.inr (.inr (.inr ⟨j, List.mem_range.mp hj, congrArg b.key (Fin.ext eq.symm)⟩)))
  have h5Agree (t : Nat) (ht : t < 4) :
      post.mem (b.dataPtr 5 + UInt64.ofNat t) = afterCpi.mem (b.dataPtr 5 + UInt64.ofNat t) := by
    have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have h5Ge : ACC_MEM_LO.toNat ≤ (b.slotPtr 5).toNat := ctx.h5Ge
    have h5NW : (b.slotPtr 5).toNat + 88 + (b.acct ⟨5, by omega⟩).data.size < 2 ^ 64 := ctx.h5NW
    have hMcSz : 16 + k8.toUInt64.toNat * 16 ≤ (b.acct ⟨5, by omega⟩).data.size := ctx.hMcSz
    have hCtxMkt := ctx.hCtxMkt
    have hMktHi := ctx.hMktHi
    have hD5 : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 := dataPtr_toNat_of_lt (by omega)
    have hOff : (b.dataPtr 5 + UInt64.ofNat t).toNat = (b.dataPtr 5).toNat + t :=
      u64_add_ofNat_toNat_noWrap (by omega)
    have hNot5 : (5 : Nat) ∉ (0 :: 1 :: 3 :: (List.range k8.toUInt64.toNat).map (6 + ·)) := by
      simp only [List.mem_cons, List.mem_map]
      rintro (h | h | h | ⟨j, _, hj⟩)
      all_goals omega
    have hL5 := cleanSlotData b (i := ⟨5, by omega⟩)
      (hLoopStack.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) ctx.hNd5 hNot5
      (show 4 ≤ (b.acct ⟨5, by omega⟩).data.size by omega)
      (x := b.dataPtr 5 + UInt64.ofNat t) (show inSpanNat (b.dataPtr 5) 4 _ from ⟨by omega, by omega⟩)
    have hS5 := ctx.hSettleStack (b.dataPtr 5 + UInt64.ofNat t) (not_or_intro (by omega) id)
    exact hL5.trans hS5
  refine ⟨fun k a ha ho hCond => ?_, fun k m1 m2 h1 h2 l1 _ => ?_⟩
  · by_cases hD : D k
    · rcases hD with rfl | rfl | rfl | rfl | ⟨j, hj, rfl⟩
      · have hEq : a = mcAcct := Option.some.inj (ha.symm.trans ctx.hMcSome)
        rcases hCond with hMod | ⟨a', ha', hSz4, hNeMag⟩
        · exact absurd (hEq ▸ ctx.hMcOwnEq) (hNotMod a.owner hMod).symm
        · exact absurd (slot5_magic_of_commit b ctx.hNd5 ctx.hWr5 ctx.hMag h5Agree ha' hSz4) hNeMag
      · exact absurd (Option.some.inj (ha.symm.trans ctx.dex.old) ▸ ctx.dex.is.1) ho
      · exact absurd (Option.some.inj (ha.symm.trans ctx.taker.old) ▸ ctx.taker.is.1) ho
      · exact absurd (Option.some.inj (ha.symm.trans ctx.lp.old) ▸ ctx.lp.is.1) ho
      · exact absurd (Option.some.inj (ha.symm.trans (ctx.mkts j hj).old) ▸ (ctx.mkts j hj).is.1) ho
    · obtain ⟨a', ha', ow, da, -⟩ := ac.present k a hD ha
      exact ⟨a', ha', ow, da⟩
  · by_cases hD : D k
    · rcases hD with rfl | rfl | rfl | rfl | ⟨j, hj, rfl⟩
      · exact absurd (ctx.hMcOwnEq.symm.trans ((Option.some.inj (ctx.hMcSome.symm.trans h1)) ▸ l1.1)) ctx.hProg4Ne
      · exact absurd (l1.2.1.symm.trans (Option.some.inj (h1.symm.trans ctx.dex.old) ▸ ctx.dex.is.2.1)) (by decide)
      · exact absurd (l1.2.1.symm.trans (Option.some.inj (h1.symm.trans ctx.taker.old) ▸ ctx.taker.is.2.1)) (by decide)
      · exact absurd (l1.2.1.symm.trans (Option.some.inj (h1.symm.trans ctx.lp.old) ▸ ctx.lp.is.2.1)) (by decide)
      · have market := ctx.mkts j hj
        have hdr := hdr_unchanged_of_memStackOr_dirtyDataSlots b memory market.nd (by simp +arith)
        have rb := (TxCommitFrame.readback_of_header (b := b) ⟨market.nd, market.wr⟩ hdr).1
        have hEq2 : m2 = (commitTx c metas sg post).acctOrEmpty (b.key ⟨6 + j, by omega⟩) :=
          (acctOrEmpty_eq_of_lookup h2).symm
        have hEq1 : m1 = b.acct ⟨6 + j, by omega⟩ := Option.some.inj (h1.symm.trans market.old)
        have after := rb.readStruct (svm_codec Market) market.fits
        have before := TxBuilderAuto.readStruct b market.nd (svm_codec Market) market.fits
        have ov := owned_valid market
        have hPreM : Market.read settlePre (b.dataPtr (6 + j)) = Market.read b.sPre (b.dataPtr (6 + j)) :=
          Market.read_eq_of_mem_agree (s1 := b.sPre) (s2 := settlePre) ov fun _ hx =>
            (cleanSlotData b ctx.hSettleMemPre market.nd (by simp +arith) market.fits hx).symm
        have hMidJ : (Market.read post (b.dataPtr (6 + j))).marketId =
            (Market.read settlePre (b.dataPtr (6 + j))).marketId := hMidLoop j hj
        change Market.readBytes _ = Market.read post (b.dataPtr (6 + j)) at after
        change Market.read b.sPre (b.dataPtr (6 + j)) = Market.readBytes _ at before
        change (Market.readBytes m2.data).marketId = (Market.readBytes m1.data).marketId
        exact (congrArg (fun x : ChainAcct => (Market.readBytes x.data).marketId) hEq2).trans
          ((congrArg Market.marketId after).trans (hMidJ.trans
            ((congrArg Market.marketId hPreM).trans ((congrArg Market.marketId before).trans
              (congrArg (fun x : ChainAcct => (Market.readBytes x.data).marketId) hEq1.symm)))))
    · obtain ⟨a', ha', -, hda, -⟩ := ac.present k m1 hD h1
      cases Option.some.inj (h2.symm.trans ha')
      exact mid_eq_of_data hda
/-- `handleTradeWithMatcher` preserves any foreign account whose owner satisfies
`MatcherPreservesModule`. -/
theorem tradeWithMatcher_preserves_module_acct {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave pid hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    {k : Pubkey} {a : ChainAcct} (ha : c.accts k = some a)
    (ho : a.owner ≠ pid) (hMod : MatcherPreservesModule a.owner hCpi) :
    ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data :=
  (tradeWithMatcher_frames_aux hB hPol hRun).1 k a ha ho (Or.inl hMod)
/-- `handleTradeWithMatcher` preserves every non-`pid` account whose post-commit magic differs
from `MAGIC_MRET`, with ZERO `MatcherPreservesModule` hypothesis. -/
theorem tradeWithMatcher_preserves_foreign_of_magic {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave pid hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    {k : Pubkey} {a a' : ChainAcct} (ha : c.accts k = some a)
    (ha' : (commitTx c metas sg post).accts k = some a')
    (ho : a.owner ≠ pid) (hSz : 4 ≤ a'.data.size) (hMag : byteArrayReadU32 a'.data 0 ≠ MAGIC_MRET) :
    a'.owner = a.owner ∧ a'.data = a.data := by
  obtain ⟨a2, ha2, hEq⟩ := (tradeWithMatcher_frames_aux hB hPol hRun).1 k a ha ho
    (Or.inr ⟨a', ha', hSz, hMag⟩)
  cases Option.some.inj (ha'.symm.trans ha2)
  exact hEq
#print axioms tradeWithMatcher_frames_aux
#print axioms tradeWithMatcher_preserves_module_acct
#print axioms tradeWithMatcher_preserves_foreign_of_magic
end Percolator.Verify.TypedCoreLiveFrameMatcher
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCoreLiveFrameMatcher."
