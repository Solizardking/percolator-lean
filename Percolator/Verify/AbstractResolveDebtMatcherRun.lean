import Percolator.Verify.AbstractResolveDebtKernels
import Percolator.Verify.AbstractResolveDebtMatcherPre

/-!
# Op 23 (`tradeWithMatcher`): running the debt induction over the settle loop (Issue #171)

Instantiates `AbstractResolveDebtMatcherLoop.settleDebtLoop` at the settle-loop entry state given by
`Op23DebtPre` (step-free statement and proof of the former `AbstractResolveDebtT4B`).
-/

namespace Percolator.Verify.AbstractResolveDebtMatcherRun

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.FrameAuto LeanSVM.Verify.AgaveAuto
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition AbstractTradeWire3 AbstractMarketSumsT1 AbstractMarketSumsT3
open AbstractMarketSumsT4 TypedChainSums AbstractMarketSumsTransport TxCommitFrame Classical
open AbstractResolveFrontedDebt TypedPnlSolvent
open AbstractResolveDebtBase AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame AbstractResolveDebtKernels
open AbstractResolveDebtLegOps AbstractResolveDebtLegRaw AbstractResolveDebtDmp
open AbstractResolveDebtClaim AbstractResolveDebtDust AbstractResolveDebtT2D AbstractResolveDebtT2E
open AbstractResolveDebtVault
open AbstractResolveDebtTradeRules AbstractResolveDebtTradeCoreA AbstractResolveDebtNettedTop
open AbstractResolveDebtTradeOp AbstractResolveDebtMatcherLoop AbstractResolveDebtMatcherPre

/-- The per-market saturation-debt cap of an Op 23 transaction, read from the entry state. -/
def op23SatCap {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c metas signers ix pid metas.length)
    (hMLen : 6 ≤ metas.length) (mk : Pubkey) : Nat :=
  acctPairDebt pflSatExcess c mk (b.key ⟨1, by omega⟩) +
  acctPairDebt pflSatExcess c mk (b.key ⟨3, by omega⟩)

/-- The output of the settle-loop debt induction at the final state of an Op 23 run. -/
structure Op23LoopOut {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    {pKeys : List Pubkey} {U : Pubkey → Nat}
    (b : TxSlotBundle c metas signers ix w.progId metas.length)
    (p : Op23DebtPre b sPost) where
  hNe13 : b.key ⟨1, Nat.lt_of_lt_of_le (by decide) (Nat.le_trans (Nat.le_add_right 6 _) p.hMLen)⟩ ≠
    b.key ⟨3, Nat.lt_of_lt_of_le (by decide) (Nat.le_trans (Nat.le_add_right 6 _) p.hMLen)⟩
  hTMem : b.key ⟨1, Nat.lt_of_lt_of_le (by decide) (Nat.le_trans (Nat.le_add_right 6 _) p.hMLen)⟩ ∈ pKeys
  hLMem : b.key ⟨3, Nat.lt_of_lt_of_le (by decide) (Nat.le_trans (Nat.le_add_right 6 _) p.hMLen)⟩ ∈ pKeys
  hSvmPreT : ∀ mk, pflLegsFor mk
      (b.acct ⟨1, Nat.lt_of_lt_of_le (by decide) (Nat.le_trans (Nat.le_add_right 6 _) p.hMLen)⟩) =
    svmPflLegs mk p.settlePre (b.dataPtr 1)
  hSvmPreL : ∀ mk, pflLegsFor mk
      (b.acct ⟨3, Nat.lt_of_lt_of_le (by decide) (Nat.le_trans (Nat.le_add_right 6 _) p.hMLen)⟩) =
    svmPflLegs mk p.settlePre (b.dataPtr 3)
  hMktPreEq : ∀ j (hj : j < p.k8.toUInt64.toNat),
    Market.read p.settlePre (b.dataPtr (6 + j)) =
      mktOf (b.acct ⟨6 + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj 6) p.hMLen⟩)
  hWfT_end : ∀ j : UInt64, j.toNat < 8 → LegWellFormed w.progId c (Leg.read sPost (legPtrAt (b.dataPtr 1) j))
  hWfL_end : ∀ j : UInt64, j.toNat < 8 → LegWellFormed w.progId c (Leg.read sPost (legPtrAt (b.dataPtr 3) j))
  hMktEnd : ∀ j (hj : j < p.k8.toUInt64.toNat),
    MktDebtOk (Market.read sPost (b.dataPtr (6 + j)))
      (svmPflLegs (b.key ⟨6 + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj 6) p.hMLen⟩) sPost (b.dataPtr 1) ++
       svmPflLegs (b.key ⟨6 + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj 6) p.hMLen⟩) sPost (b.dataPtr 3) ++
       progOtherLegs2 w.progId (b.key ⟨6 + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj 6) p.hMLen⟩) c pKeys
         (b.key ⟨1, Nat.lt_of_lt_of_le (by decide) (Nat.le_trans (Nat.le_add_right 6 _) p.hMLen)⟩)
         (b.key ⟨3, Nat.lt_of_lt_of_le (by decide) (Nat.le_trans (Nat.le_add_right 6 _) p.hMLen)⟩))
      (U (b.key ⟨6 + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj 6) p.hMLen⟩) +
        op23SatCap b (Nat.le_trans (Nat.le_add_right 6 _) p.hMLen)
          (b.key ⟨6 + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj 6) p.hMLen⟩))
  hOthEnd : ∀ mk M, (∀ j (hj : j < p.k8.toUInt64.toNat), 0 ≤ j →
      mk ≠ b.key ⟨6 + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj 6) p.hMLen⟩) →
    (sideRaw SIDE_LONG (svmPflLegs mk sPost (b.dataPtr 1)) =
        sideRaw SIDE_LONG (svmPflLegs mk p.settlePre (b.dataPtr 1)) ∧
     sideRaw SIDE_SHORT (svmPflLegs mk sPost (b.dataPtr 1)) =
        sideRaw SIDE_SHORT (svmPflLegs mk p.settlePre (b.dataPtr 1)) ∧
     unrealLong M (svmPflLegs mk sPost (b.dataPtr 1)) =
        unrealLong M (svmPflLegs mk p.settlePre (b.dataPtr 1)) ∧
     unrealShort M (svmPflLegs mk sPost (b.dataPtr 1)) =
        unrealShort M (svmPflLegs mk p.settlePre (b.dataPtr 1))) ∧
    (sideRaw SIDE_LONG (svmPflLegs mk sPost (b.dataPtr 3)) =
        sideRaw SIDE_LONG (svmPflLegs mk p.settlePre (b.dataPtr 3)) ∧
     sideRaw SIDE_SHORT (svmPflLegs mk sPost (b.dataPtr 3)) =
        sideRaw SIDE_SHORT (svmPflLegs mk p.settlePre (b.dataPtr 3)) ∧
     unrealLong M (svmPflLegs mk sPost (b.dataPtr 3)) =
        unrealLong M (svmPflLegs mk p.settlePre (b.dataPtr 3)) ∧
     unrealShort M (svmPflLegs mk sPost (b.dataPtr 3)) =
        unrealShort M (svmPflLegs mk p.settlePre (b.dataPtr 3)))

/-- The settle-loop debt induction, run from the settle entry state of an Op 23 transaction. -/
theorem op23_run_debt_loop {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    {pKeys : List Pubkey} {U : Pubkey → Nat}
    (b : TxSlotBundle c metas signers ix w.progId metas.length)
    (inv : DebtChainInv w.progId c pKeys U) (p : Op23DebtPre b sPost) :
    Nonempty (Op23LoopOut (pKeys := pKeys) (U := U) b p) := by
  have hMLen := p.hMLen
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  let k := p.k8.toUInt64.toNat
  have same {j : Fin metas.length} {size : UInt64} {magic : UInt32} (o : Owned b j size magic) (hne : j.val ≠ 5) :
      AccMemUnchanged b.sPre p.settlePre (b.dataPtr j.val) size :=
    fun _ hx => (cleanSlotData _ p.hSettleMemPre o.nd (by simpa using hne) o.fits hx).symm
  have hMktPreEq (j : Nat) (hj : j < k) :
      Market.read p.settlePre (b.dataPtr (6 + j)) = mktOf (b.acct ⟨6 + j, by omega⟩) := by
    rw [Market.read_eq_of_mem_agree (owned_valid (p.mkts j hj)) (same (p.mkts j hj) (show 6 + j ≠ 5 by omega))]
    exact TxBuilderAuto.readStruct b (p.mkts j hj).nd (svm_codec Market) (p.mkts j hj).fits
  have hLegsPre (idx : Fin metas.length) (o : Owned b idx PflOff.size MAGIC_PORTFOLIO) (hne : idx.val ≠ 5) :
      ∀ j < 8, legOf (b.acct idx) j = Leg.read p.settlePre (legPtrAt (b.dataPtr idx.val) (UInt64.ofNat j)) := by
    intro j hj
    have h1 := (portfolioLayout.readBytes_pre b (i := idx) o.nd o.fits).2.1 j hj
    have hJ : (UInt64.ofNat j).toNat < 8 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hj
    have hPtr := legLayout_ptr (b.dataPtr idx.val) (UInt64.ofNat j)
    have h2 : Leg.read p.settlePre (legPtrAt (b.dataPtr idx.val) (UInt64.ofNat j)) =
        Leg.read b.sPre (legPtrAt (b.dataPtr idx.val) (UInt64.ofNat j)) :=
      Leg.read_eq_of_mem_agree (hPtr ▸ legLayout.elemSpan_valid (owned_valid o) hJ) fun x hx =>
        same o hne x (legLayout.elemSpan_sub_totalSpan (owned_valid o) hJ (hPtr.symm ▸ hx))
    exact h1.trans h2.symm
  have hLegsPreT := hLegsPre ⟨1, by omega⟩ p.taker (by simp)
  have hLegsPreL := hLegsPre ⟨3, by omega⟩ p.lp (by simp)
  have hKeyRdSettle : ∀ j (hj : j < k),
      readPubkey p.settlePre (AccountView.keyPtr (b.slotPtr (6 + j))) = b.key ⟨6 + j, by omega⟩ := fun j hj => by
    obtain ⟨hGeJ, hNWJ, _⟩ := b.slot_info (p.mkts j hj).nd
    change ACC_MEM_LO.toNat ≤ (b.slotPtr (6 + j)).toNat at hGeJ
    change (b.slotPtr (6 + j)).toNat + 88 + (b.acct ⟨6 + j, by omega⟩).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at hNWJ
    have hKeyOff : ABI.accKeyOffset.toNat = 8 := rfl
    have hKp : (AccountView.keyPtr (b.slotPtr (6 + j))).toNat = (b.slotPtr (6 + j)).toNat + 8 := by
      unfold AccountView.keyPtr
      rw [u64_add_toNat_noWrap (by omega), hKeyOff]
    have hEq : readPubkey p.settlePre (AccountView.keyPtr (b.slotPtr (6 + j))) =
        readPubkey b.sPre (AccountView.keyPtr (b.slotPtr (6 + j))) :=
      readPubkey_eq_of_mem_agree (by omega) fun x hx => p.hSettleMemPre x (not_or.mpr ⟨by
        unfold inSpanNat at hx
        omega, fun h5 => by
          obtain ⟨slot, hSl, _, hIn5⟩ := h5
          have hS5 : slot = ⟨5, by omega⟩ := Fin.ext (List.mem_singleton.mp hSl)
          rw [hS5] at hIn5
          have hDisj := serializeTx_nonDup_disj_slots c metas signers ix w.progId b.hB
            (Nat.lt_of_lt_of_le (show 6 + j < metas.length by omega) b.hLen)
            (Nat.lt_of_lt_of_le (show 5 < metas.length by omega) b.hLen)
            (by omega) (b.hNonDup ⟨6 + j, by omega⟩ (p.mkts j hj).nd) (b.hNonDup ⟨5, by omega⟩ p.hNd5)
          change (b.slotPtr (6 + j)).toNat + 88 + (b.acct ⟨6 + j, by omega⟩).data.size +
              ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr 5).toNat ∨
            (b.slotPtr 5).toNat + 88 + (b.acct ⟨5, by omega⟩).data.size +
              ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr (6 + j)).toNat at hDisj
          unfold inSlotFull inSpanNat at hIn5
          change (b.slotPtr 5).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr 5).toNat +
            (88 + (b.acct ⟨5, by omega⟩).data.size + ABI.maxPermittedDataIncrease.toNat) at hIn5
          unfold inSpanNat at hx
          omega⟩)
    exact hEq.trans (TxBuilderAuto.slotHeader b (p.mkts j hj).nd).key
  have hNe13 : b.key ⟨1, by omega⟩ ≠ b.key ⟨3, by omega⟩ := b.key_ne (by simp) p.taker.nd p.lp.nd
  have hTMem : b.key ⟨1, by omega⟩ ∈ pKeys := inv.2.1 _ _ p.taker.old p.taker.is
  have hLMem : b.key ⟨3, by omega⟩ ∈ pKeys := inv.2.1 _ _ p.lp.old p.lp.is
  have hSvmPreT (mk : Pubkey) : pflLegsFor mk (b.acct ⟨1, by omega⟩) = svmPflLegs mk p.settlePre (b.dataPtr 1) :=
    (svmPflLegs_eq_pflLegsFor fun j hj => (hLegsPreT j hj).symm).symm
  have hSvmPreL (mk : Pubkey) : pflLegsFor mk (b.acct ⟨3, by omega⟩) = svmPflLegs mk p.settlePre (b.dataPtr 3) :=
    (svmPflLegs_eq_pflLegsFor fun j hj => (hLegsPreL j hj).symm).symm
  obtain ⟨hWfT_end, hWfL_end, hMktEnd0, hOthEnd⟩ :=
    settleDebtLoop b (i := 0) (k := p.k8.toUInt64) (s := p.settlePre)
      (ext := fun mk => progOtherLegs2 w.progId mk c pKeys (b.key ⟨1, by omega⟩) (b.key ⟨3, by omega⟩))
      (U := U) (satCap := op23SatCap b (by omega))
      (Nat.zero_le _) p.hk8 hMLen p.hArgsCtx p.hCtxMkt p.hMktHi
      (show (8 - 0) * 3368 + 2300 ≤ _ by simpa using p.hSettleSpLo) p.hSettleSpHi
      p.hSettleC1 p.hSettleC3 p.hSettleC4 p.dex p.taker p.lp p.mkts
      (fun j _ => p.hSettleMktArr j) hKeyRdSettle p.hTail
      (fun j hj => by
        rw [← (UInt64.ofNat_toNat : UInt64.ofNat j.toNat = j), ← hLegsPreT j.toNat hj]
        exact inv.2.2.1 _ _ p.taker.old p.taker.is j.toNat hj)
      (fun j hj => by
        rw [← (UInt64.ofNat_toNat : UInt64.ofNat j.toNat = j), ← hLegsPreL j.toNat hj]
        exact inv.2.2.1 _ _ p.lp.old p.lp.is j.toNat hj)
      (fun j hj => by
        have hP2 := progMarketLegs_perm_split2 (mk := b.key ⟨6 + j, by omega⟩) inv.1 hNe13 hTMem hLMem
          p.taker.old p.taker.is p.lp.old p.lp.is
        have hOk := mktDebtOk_perm hP2 (inv.2.2.2 _ _ (p.mkts j hj).old (p.mkts j hj).is)
        rw [hMktPreEq j hj, ← hSvmPreT, ← hSvmPreL]
        exact hOk)
      (fun j hj => by
        have hT := svmPflSat_eq_pflSatExcess (mk := b.key ⟨6 + j, by omega⟩)
          (M := Market.read p.settlePre (b.dataPtr (6 + j))) (mA := b.acct ⟨6 + j, by omega⟩)
          (pA := b.acct ⟨1, by omega⟩) (s := p.settlePre) (p := b.dataPtr 1) (hMktPreEq j hj)
          (fun l hl => (hLegsPreT l hl).symm)
        have hL := svmPflSat_eq_pflSatExcess (mk := b.key ⟨6 + j, by omega⟩)
          (M := Market.read p.settlePre (b.dataPtr (6 + j))) (mA := b.acct ⟨6 + j, by omega⟩)
          (pA := b.acct ⟨3, by omega⟩) (s := p.settlePre) (p := b.dataPtr 3) (hMktPreEq j hj)
          (fun l hl => (hLegsPreL l hl).symm)
        rw [hT, hL]
        simp only [op23SatCap, acctPairDebt, (p.mkts j hj).old, p.taker.old, p.lp.old]
        exact Nat.le_refl _)
  refine ⟨{
    hNe13 := hNe13
    hTMem := hTMem
    hLMem := hLMem
    hSvmPreT := hSvmPreT
    hSvmPreL := hSvmPreL
    hMktPreEq := hMktPreEq
    hWfT_end := hWfT_end
    hWfL_end := hWfL_end
    hMktEnd := fun j hj => by
      have h0 := hMktEnd0 j hj
      rw [ite_eq_left (show (0 : UInt64).toNat ≤ j from Nat.zero_le _)] at h0
      exact h0
    hOthEnd := fun mk M hClean => hOthEnd mk M (fun j hj _ => hClean j hj (Nat.zero_le _))
  }⟩

end Percolator.Verify.AbstractResolveDebtMatcherRun

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtMatcherRun."
