/-
  Percolator.Verify.AbstractCoreMaintBridge
  Shared `mapRemove`, `AbsRel` update bridges for Op 22 (`setPortfolioMatcher`) and
  Op 15 (`closeAccount`), lamports-avoidance, and market-close zero-pool extraction.
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCoreHelpers
import Percolator.Verify.AbstractSimpleSpecs
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCoreMaintBridge

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Core.SimpleOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractSimpleSpecs
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers

/-! ## 1. Functional Map Removal & `AbsRel` Bridges -/

/-- Pointwise functional map removal on `Pubkey → Option α`. -/
def mapRemove {α : Type} (f : Pubkey → Option α) (k : Pubkey) : Pubkey → Option α :=
  fun x => if x = k then none else f x

@[simp] theorem mapRemove_self {α : Type} (f : Pubkey → Option α) (k : Pubkey) :
    mapRemove f k k = none := by
  simp [mapRemove]

theorem mapRemove_ne {α : Type} (f : Pubkey → Option α) {k x : Pubkey} (hne : x ≠ k) :
    mapRemove f k x = f x := by
  simp [mapRemove, hne]

/-- `AbsRel` update bridge for single-portfolio ops (Op 22 `SetPortfolioMatcher`). -/
theorem absRel_pfl_step {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld}
    {kPfl : Pubkey} {aP aP' : ChainAcct} {p' : PortfolioState}
    (hR : AbsRel progId c w) (hSlot : c'.slot = c.slot)
    (hP : c.accts kPfl = some aP) (hPSz : aP.data.size = 976)
    (hP' : c'.accts kPfl = some aP') (hIsP' : IsPflAcct progId aP')
    (hHdrP' : pflOf aP' = p'.hdr) (hLegsP' : ∀ j : Fin 8, legOf aP' j.val = p'.legs j)
    (hOth : ∀ k, k ≠ kPfl → AcctUntouched c c' k) :
    AbsRel progId c' { w with portfolios := mapUpdate w.portfolios kPfl p' } := by
  have szP : AcctHasSize c c' kPfl 976 := ⟨aP, aP', hP, hP', hPSz, pfl_size_val ▸ hIsP'.2.1⟩
  refine ⟨by rw [hSlot, hR.slotEq], fun k d => ?_, fun k m => ?_, fun k p => ?_, fun k bal => ?_⟩
  · exact dex_rel_of_other hR (if h0 : k = kPfl then Or.inr ⟨976, by decide, h0 ▸ szP⟩ else Or.inl (hOth k h0)) d
  · exact mkt_rel_of_other hR (if h0 : k = kPfl then Or.inr ⟨976, by decide, h0 ▸ szP⟩ else Or.inl (hOth k h0)) m
  · dsimp only
    by_cases h0 : k = kPfl
    · subst h0
      rw [mapUpdate_self]
      constructor
      · intro h
        cases h
        exact ⟨aP', hP', hIsP', hHdrP', hLegsP'⟩
      · rintro ⟨a, ha, -, hH', hL'⟩
        have hEq := Option.some.inj (ha.symm.trans hP')
        subst hEq
        cases p'
        cases p
        congr 2
        · exact hHdrP'.symm.trans hH'
        · funext j
          exact (hLegsP' j).symm.trans (hL' j)
    · rw [mapUpdate_ne _ _ h0]
      exact pfl_rel_of_other hR (Or.inl (hOth k h0)) p
  · exact spl_rel_of_other hR (if h0 : k = kPfl then Or.inr ⟨976, by decide, h0 ▸ szP⟩ else Or.inl (hOth k h0)) bal

/-- `AbsRel` update bridge for portfolio close (Op 15 `CloseAccount`, portfolio branch). -/
theorem absRel_closePfl_step {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld}
    {kPfl : Pubkey} {aP aP' : ChainAcct}
    (hR : AbsRel progId c w) (hSlot : c'.slot = c.slot)
    (hP : c.accts kPfl = some aP) (hPSz : aP.data.size = 976)
    (hP' : c'.accts kPfl = some aP') (hP'Sz : aP'.data.size = 976)
    (hNotP' : ¬ IsPflAcct progId aP')
    (hOth : ∀ k, k ≠ kPfl → AcctUntouched c c' k) :
    AbsRel progId c' { w with portfolios := mapRemove w.portfolios kPfl } := by
  have szP : AcctHasSize c c' kPfl 976 := ⟨aP, aP', hP, hP', hPSz, hP'Sz⟩
  refine ⟨by rw [hSlot, hR.slotEq], fun k d => ?_, fun k m => ?_, fun k p => ?_, fun k bal => ?_⟩
  · exact dex_rel_of_other hR (if h0 : k = kPfl then Or.inr ⟨976, by decide, h0 ▸ szP⟩ else Or.inl (hOth k h0)) d
  · exact mkt_rel_of_other hR (if h0 : k = kPfl then Or.inr ⟨976, by decide, h0 ▸ szP⟩ else Or.inl (hOth k h0)) m
  · dsimp only
    by_cases h0 : k = kPfl
    · subst h0
      rw [mapRemove_self]
      constructor
      · intro h
        cases h
      · rintro ⟨a, ha, hIs, -, -⟩
        exact absurd (Option.some.inj (ha.symm.trans hP') ▸ hIs) hNotP'
    · rw [mapRemove_ne _ h0]
      exact pfl_rel_of_other hR (Or.inl (hOth k h0)) p
  · exact spl_rel_of_other hR (if h0 : k = kPfl then Or.inr ⟨976, by decide, h0 ▸ szP⟩ else Or.inl (hOth k h0)) bal

/-- `AbsRel` update bridge for market close (Op 15 `CloseAccount`, market branch). -/
theorem absRel_closeMkt_step {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld}
    {kMkt : Pubkey} {aM aM' : ChainAcct}
    (hR : AbsRel progId c w) (hSlot : c'.slot = c.slot)
    (hM : c.accts kMkt = some aM) (hMSz : aM.data.size = 464)
    (hM' : c'.accts kMkt = some aM') (hM'Sz : aM'.data.size = 464)
    (hNotM' : ¬ IsMktAcct progId aM')
    (hOth : ∀ k, k ≠ kMkt → AcctUntouched c c' k) :
    AbsRel progId c' { w with markets := mapRemove w.markets kMkt } := by
  have szM : AcctHasSize c c' kMkt 464 := ⟨aM, aM', hM, hM', hMSz, hM'Sz⟩
  refine ⟨by rw [hSlot, hR.slotEq], fun k d => ?_, fun k m => ?_, fun k p => ?_, fun k bal => ?_⟩
  · exact dex_rel_of_other hR (if h0 : k = kMkt then Or.inr ⟨464, by decide, h0 ▸ szM⟩ else Or.inl (hOth k h0)) d
  · dsimp only
    by_cases h0 : k = kMkt
    · subst h0
      rw [mapRemove_self]
      constructor
      · intro h
        cases h
      · rintro ⟨a, ha, hIs, -⟩
        exact absurd (Option.some.inj (ha.symm.trans hM') ▸ hIs) hNotM'
    · rw [mapRemove_ne _ h0]
      exact mkt_rel_of_other hR (Or.inl (hOth k h0)) m
  · exact pfl_rel_of_other hR (if h0 : k = kMkt then Or.inr ⟨464, by decide, h0 ▸ szM⟩ else Or.inl (hOth k h0)) p
  · exact spl_rel_of_other hR (if h0 : k = kMkt then Or.inr ⟨464, by decide, h0 ▸ szM⟩ else Or.inl (hOth k h0)) bal

/-! ## 2. Lamports-Avoidance & CloseAccount Branch Guards -/

/-- Lamports writes on any non-dup slot avoid all slot headers and account data regions. -/
theorem maint_lamports_avoid {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {p : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix p k)
    {i : Fin k} (ndi : b.nonDup i = true) {D : Pubkey → Prop} :
    AgaveAuto.SlotsAvoid c metas signers D (inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8) := by
  intro j hj hndj _ x hx hLam
  have hIi := serializeTx_slot_info c metas signers ix p b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i ndi)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : (80 : UInt64).toNat = 80 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  unfold inSpan TxSlotBundle.slotPtr TxSlotBundle.specs at hLam
  rw [u64_add_toNat_noWrap (by omega)] at hLam
  by_cases hEq : i.val = j
  · subst hEq
    unfold inSlotHeaderOrData inSpanNat AccountView.dataPtr at hx
    rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)] at hx
    omega
  · have hFullJ := inSlotHeaderOrData_sub_inSlotFull (serializeTx_slot_info c metas signers ix p b.hB hj hndj).2.1 hx
    unfold inSlotFull inSpanNat at hFullJ
    rcases serializeTx_nonDup_disj_slots c metas signers ix p b.hB
      (Nat.lt_of_lt_of_le i.isLt b.hLen) hj hEq (b.hNonDup i ndi) hndj with h | h
    · omega
    · omega

/-- Extracts `dlen = PflOff.size` on portfolio close and
    `dlen = Market.size ∧ insurance = 0 ∧ buffer = 0 ∧ rewardAccrued = 0` on market close. -/
theorem close_account_branch_guards {progId : Pubkey} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (b : CloseAccountAccs.Bundle c metas signers ix progId)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    ((b.tx.sPre.readU32 (b.tx.dataPtr 0) = MAGIC_PORTFOLIO →
        b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = PflOff.size) ∧
     (b.tx.sPre.readU32 (b.tx.dataPtr 0) = MAGIC_MARKET →
        b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = Market.size ∧
        b.tx.sPre.readU64 (b.tx.dataPtr 0 + Market.insuranceOff) = 0 ∧
        b.tx.sPre.readU64 (b.tx.dataPtr 0 + Market.bufferOff) = 0 ∧
        b.tx.sPre.readU64 (b.tx.dataPtr 0 + Market.rewardAccruedOff) = 0)) := by
  obtain ⟨⟨_, _, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, bx, rfl, rfl, rfl, rfl, rfl⟩ := CloseAccountAccs.unpack_sound bounds unpack
  clear unpack
  dsimp only at run
  iterate 3 svm_peel_step run
  obtain ⟨⟨⟩, _, hk, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, rfl⟩ := (requireKeyNe_ok_iff ..).mp hk
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_requireKeyEq_ok run
  svm_peel_all run
  simp only [PortfolioHeader.magicOff, u64_add_0] at run
  constructor
  · intro hPfl
    change (serializeTx c metas signers ix progId).readU32
      (AccountView.dataPtr (bx.tx.slotPtr 0)) = MAGIC_PORTFOLIO at hPfl
    rw [hPfl] at run
    simp only [beq_self_eq_true, ↓reduceIte] at run
    obtain ⟨szEq, _⟩ := Verify.bind_require_ok run
    exact beq_iff_eq.mp szEq
  · intro hMkt
    change (serializeTx c metas signers ix progId).readU32
      (AccountView.dataPtr (bx.tx.slotPtr 0)) = MAGIC_MARKET at hMkt
    rw [hMkt] at run
    simp only [show (MAGIC_MARKET == MAGIC_PORTFOLIO) = false from rfl, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨szEq, run⟩ := Verify.bind_require_ok run
    obtain ⟨_, run⟩ := Verify.bind_require_ok run
    svm_peel_all run
    have g : ((((((((((bx.tx.sPre.readU64 (AccountView.dataPtr (bx.tx.slotPtr 0) + Market.oiLongOff) = 0 ∧
      bx.tx.sPre.readU64 (AccountView.dataPtr (bx.tx.slotPtr 0) + Market.oiShortOff) = 0) ∧
      bx.tx.sPre.readU64 (AccountView.dataPtr (bx.tx.slotPtr 0) + Market.rawBasisLongOff) = 0) ∧
      bx.tx.sPre.readU64 (AccountView.dataPtr (bx.tx.slotPtr 0) + Market.rawBasisShortOff) = 0) ∧
      bx.tx.sPre.readU64 (AccountView.dataPtr (bx.tx.slotPtr 0) + Market.insuranceOff) = 0) ∧
      bx.tx.sPre.readU64 (AccountView.dataPtr (bx.tx.slotPtr 0) + Market.insFrontedOff) = 0) ∧
      bx.tx.sPre.readU64 (AccountView.dataPtr (bx.tx.slotPtr 0) + Market.bufferOff) = 0) ∧
      bx.tx.sPre.readU64 (AccountView.dataPtr (bx.tx.slotPtr 0) + Market.realizedPoolOff) = 0) ∧
      bx.tx.sPre.readU64 (AccountView.dataPtr (bx.tx.slotPtr 0) + Market.rewardAccruedOff) = 0) ∧
      bx.tx.sPre.readU64 (AccountView.dataPtr (bx.tx.slotPtr 0) + Market.activeLegsOff) = 0) ∧
      bx.tx.sPre.readU64 (AccountView.dataPtr (bx.tx.slotPtr 0) + Market.totalPosPnlOff) = 0) := by
      assumption
    exact ⟨beq_iff_eq.mp szEq, g.1.1.1.1.1.1.2, g.1.1.1.1.2, g.1.1.2⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreMaintBridge."

end Percolator.Verify.AbstractCoreMaintBridge
