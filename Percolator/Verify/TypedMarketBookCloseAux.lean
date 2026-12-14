import Percolator.Verify.TypedMarketBookBase

/-!
# `closeAccount` Zero-Book & All-Inactive Guards (Issue #146)

Extracts zero book fields (`rawBasisLong = 0`, `rawBasisShort = 0`, `activeLegs = 0`,
`totalPosPnl = 0`, `realizedPool = 0`) on market close and all-8-slots-inactive on portfolio close.
-/

namespace Percolator.Verify.TypedMarketBookCloseAux

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.SimpleOps Percolator.TypedAccounts
open TypedChainComposition TypedChainSums TypedMarketSumsTransport Classical TypedSimpleSpecs
open AgaveAuto TxCommitFrame TypedMarketBookBase

private theorem checkAllLegsFlatLoop_ok (pflData : UInt64) :
    ∀ (n : Nat) (idx : UInt64), idx.toNat + n = 8 → ∀ {s t : SvmState},
    Core.Kernels.checkAllLegsFlatLoop pflData idx s = .ok () t →
    t = s ∧ ∀ j : Nat, idx.toNat ≤ j → j < 8 →
      s.readU8 (Core.Kernels.legPtrAt pflData (UInt64.ofNat j) + Leg.activeOff) = 0 := by
  intro n
  induction n with
  | zero =>
    intro idx hn s t h
    unfold Core.Kernels.checkAllLegsFlatLoop at h
    have hge : idx ≥ MAX_LEGS := UInt64.le_iff_toNat_le.mpr (by
      change 8 ≤ idx.toNat
      omega)
    simp only [hge, ↓reduceDIte] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨rfl, fun j hj1 hj2 => by omega⟩
  | succ n ih =>
    intro idx hn s t h
    unfold Core.Kernels.checkAllLegsFlatLoop at h
    have hlt : ¬ (idx ≥ MAX_LEGS) := fun hge => by
      have : 8 ≤ idx.toNat := UInt64.le_iff_toNat_le.mp hge
      omega
    simp only [hlt, ↓reduceDIte] at h
    obtain ⟨a0, s1, h1, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hA0, hs1⟩ := (Leg.get_active_ok_iff ..).mp h1
    subst s1
    obtain ⟨sd0, sB, h2, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, hsB⟩ := (Leg.get_side_ok_iff ..).mp h2
    subst sB
    obtain ⟨hReq, hNext⟩ := SvmPeel.bind_require_ok h
    have hA0Eq : s.readU8 (Core.Kernels.legPtrAt pflData idx + Leg.activeOff) = 0 := by
      have ha : (a0 == 0) = true := (Bool.and_eq_true _ _).mp hReq |>.1
      exact hA0.symm.trans (beq_iff_eq.mp ha)
    have hadd : (idx + 1).toNat = idx.toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨rfl, hRest⟩ := ih (idx + 1) (by omega) hNext
    refine ⟨rfl, fun j hj1 hj2 => ?_⟩
    by_cases heq : j = idx.toNat
    · subst heq
      simpa only [UInt64.ofNat_toNat] using hA0Eq
    · exact hRest j (by omega) hj2

/-- Market-close zero-book extraction for `handleCloseAccount`. -/
theorem close_market_book_zero {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (b : Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix w.progId)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () sPost)
    {a : ChainAcct} (ha : c.accts b.accKey = some a) (live : IsMktAcct w.progId a) :
    (mktOf a).rawBasisLong = 0 ∧ (mktOf a).rawBasisShort = 0 ∧ (mktOf a).activeLegs = 0 ∧
    (mktOf a).totalPosPnl = 0 ∧ (mktOf a).realizedPool = 0 := by
  have old : b.tx.acct 0 = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
  have slot := ConstructiveChainAuto.slotFacts b.tx (k := 0) (by decide) b.acc_nonDup
  have size : (b.tx.acct 0).data.size = Market.size.toNat := old ▸ live.2.1
  have magic := (slot.readU32 0 (show (0 : UInt64).toNat + 4 ≤ (b.tx.acct 0).data.size from size ▸ by decide)).trans
    (show byteArrayReadU32 (b.tx.acct 0).data 0 = MAGIC_MARKET from old ▸ live.2.2)
  simp only [u64_add_0] at magic
  obtain ⟨⟨_, _, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, bx, rfl, rfl, rfl, rfl, rfl⟩ := Core.SimpleOps.CloseAccountAccs.unpack_sound bounds unpack
  change (serializeTx c metas signers ix w.progId).readU32
    (AccountView.dataPtr (bx.tx.slotPtr 0)) = MAGIC_MARKET at magic
  clear unpack
  dsimp only at run
  iterate 3 svm_peel_step run
  obtain ⟨⟨⟩, _, hk, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, rfl⟩ := (requireKeyNe_ok_iff ..).mp hk
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_requireKeyEq_ok run
  svm_peel_all run
  simp only [PortfolioHeader.magicOff, u64_add_0] at run
  rw [magic] at run
  simp only [show (MAGIC_MARKET == MAGIC_PORTFOLIO) = false from rfl, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte] at run
  have factored : (closeMarketChecks (AccountView.dataPtr (bx.tx.slotPtr 0))
    (bx.tx.sPre.readU64 (bx.tx.slotPtr 0 + ABI.accDataLenOffset)) >>= fun words => do
      zeroWordsRun (AccountView.dataPtr (bx.tx.slotPtr 0)) words
      PortfolioHeader.set_magic (AccountView.dataPtr (bx.tx.slotPtr 0)) MAGIC_CLOSED
      let al ← AccountView.lamports (bx.tx.slotPtr 0)
      let dl ← AccountView.lamports bx.destPtr
      AccountView.setLamports bx.destPtr (← checkedAdd64 dl al)
      AccountView.setLamports (bx.tx.slotPtr 0) 0) bx.tx.sPre = .ok () sPost := by
    simpa only [closeMarketChecks, bind_assoc, TxSlotBundle.sPre] using run
  obtain ⟨_, _, checked, _⟩ := (bind_ok_iff ..).mp factored
  unfold closeMarketChecks at checked
  svm_peel_all checked
  have hOldX : bx.tx.acct 0 = a := by
    have hk : bx.tx.key 0 = b.accKey := rfl
    change c.acctOrEmpty (bx.tx.key 0) = a
    rw [hk]
    exact AgaveAuto.acctOrEmpty_eq_of_lookup ha
  have hFit : Market.size.toNat ≤ (bx.tx.acct 0).data.size := by
    rw [hOldX, live.2.1]
    exact Nat.le_refl _
  have pre := Market.readBytes_eq_read_pre bx.tx bx.acc_nonDup hFit
  have hm : mktOf a = Market.read bx.tx.sPre (AccountView.dataPtr (bx.tx.slotPtr 0)) :=
    (congrArg mktOf hOldX.symm).trans pre
  rw [hm]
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
    bx.tx.sPre.readU64 (AccountView.dataPtr (bx.tx.slotPtr 0) + Market.totalPosPnlOff) = 0) := by assumption
  exact ⟨g.1.1.1.1.1.1.1.1.2, g.1.1.1.1.1.1.1.2, g.1.2, g.2, g.1.1.1.2⟩

/-- Portfolio-close all-legs-inactive extraction for `handleCloseAccount`. -/
theorem close_pfl_all_inactive {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (b : Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix w.progId)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () sPost)
    {a : ChainAcct} (ha : c.accts b.accKey = some a) (live : IsPflAcct w.progId a) :
    ∀ j < 8, (legOf a j).active = 0 := by
  have old : b.tx.acct 0 = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
  have slot := ConstructiveChainAuto.slotFacts b.tx (k := 0) (by decide) b.acc_nonDup
  have size : (b.tx.acct 0).data.size = portfolioLayout.totalSize.toNat := old ▸ live.2.1
  have magic := (slot.readU32 0 (show (0 : UInt64).toNat + 4 ≤ (b.tx.acct 0).data.size from size ▸ by decide)).trans
    (show byteArrayReadU32 (b.tx.acct 0).data 0 = MAGIC_PORTFOLIO from old ▸ live.2.2)
  simp only [u64_add_0] at magic
  obtain ⟨⟨_, _, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, bx, rfl, rfl, rfl, rfl, rfl⟩ := Core.SimpleOps.CloseAccountAccs.unpack_sound bounds unpack
  change (serializeTx c metas signers ix w.progId).readU32
    (AccountView.dataPtr (bx.tx.slotPtr 0)) = MAGIC_PORTFOLIO at magic
  clear unpack
  dsimp only at run
  iterate 3 svm_peel_step run
  obtain ⟨⟨⟩, _, hk, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, rfl⟩ := (requireKeyNe_ok_iff ..).mp hk
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_requireKeyEq_ok run
  svm_peel_all run
  simp only [PortfolioHeader.magicOff, u64_add_0] at run
  rw [magic] at run
  simp only [beq_self_eq_true, ↓reduceIte] at run
  svm_peel_step run
  obtain ⟨⟨⟩, _, hOwn, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, rfl⟩ := (PortfolioHeader.require_owner_ok_iff ..).mp hOwn
  svm_peel_all run
  obtain ⟨⟨⟩, _, hLoop, _⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, hAll⟩ := checkAllLegsFlatLoop_ok _ 8 0 rfl hLoop
  have hOldX : bx.tx.acct 0 = a := by
    have hk : bx.tx.key 0 = b.accKey := rfl
    change c.acctOrEmpty (bx.tx.key 0) = a
    rw [hk]
    exact AgaveAuto.acctOrEmpty_eq_of_lookup ha
  have hFit : portfolioLayout.totalSize.toNat ≤ (bx.tx.acct 0).data.size := by
    rw [hOldX, live.2.1]
    exact Nat.le_refl _
  obtain ⟨_, hLegs, _⟩ := portfolioLayout.readBytes_pre bx.tx (i := 0) bx.acc_nonDup hFit
  intro j hj
  have hL : legOf a j = Leg.read bx.tx.sPre
      (Core.Kernels.legPtrAt (AccountView.dataPtr (bx.tx.slotPtr 0)) (UInt64.ofNat j)) :=
    (congrArg (fun x => legOf x j) hOldX.symm).trans (hLegs j hj)
  rw [hL]
  exact hAll j (Nat.zero_le j) hj

#print axioms close_market_book_zero
#print axioms close_pfl_all_inactive

end Percolator.Verify.TypedMarketBookCloseAux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookCloseAux."
