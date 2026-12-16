/- Percolator.Verify.AbstractCoreAdminCommit: commit bridges for Op 1, Op 2, Op 3. -/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCoreHelpers
import Percolator.Verify.AbstractCorePoolBridge
import Percolator.Verify.TypedSimpleWire
import Percolator.Verify.AbstractCoreExactRules

namespace Percolator.Verify.AbstractCoreAdminCommit
open LeanSVM LeanSVM.Verify Percolator Percolator.TypedAccounts
open Percolator.Core.SimpleOps Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractSimpleSpecs
open Percolator.Verify.TypedSimpleWire Percolator.Verify.AbstractVaultSpecs Percolator.Verify.AbstractToken2022VaultCpi
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractCorePoolBridge

/-! ## 1. `AbsRel` Update Bridge for Single-Portfolio Creation -/

/-- `AbsRel` update bridge for `CreatePortfolio` (Op 2): initializes a portfolio at `kPfl`. -/
theorem absRel_pfl_step {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld}
    {kPfl : Pubkey} {aP aP' : ChainAcct} {p' : PortfolioState}
    (hR : AbsRel progId c w) (hSlot : c'.slot = c.slot)
    (hP : c.accts kPfl = some aP) (hPSz : aP.data.size = 976)
    (hP' : c'.accts kPfl = some aP') (hIsP' : IsPflAcct progId aP')
    (hHdrP' : pflOf aP' = p'.hdr) (hLegsP' : ∀ j : Fin 8, legOf aP' j.val = p'.legs j)
    (hOth : ∀ k, k ≠ kPfl → AcctUntouched c c' k) :
    AbsRel progId c' { w with portfolios := mapUpdate w.portfolios kPfl p' } := by
  have szP : AcctHasSize c c' kPfl 976 := ⟨aP, aP', hP, hP', hPSz, pfl_size_val ▸ hIsP'.2.1⟩
  have hO (n : Nat) (hn : 976 ≠ n) (k : Pubkey) : AcctUntouched c c' k ∨ ∃ m, m ≠ n ∧ AcctHasSize c c' k m := by
    by_cases h0 : k = kPfl
    · exact Or.inr ⟨976, hn, h0 ▸ szP⟩
    · exact Or.inl (hOth k h0)
  refine ⟨by rw [hSlot, hR.slotEq], fun k d => dex_rel_of_other hR (hO 136 (by decide) k) d,
    fun k m => mkt_rel_of_other hR (hO 464 (by decide) k) m, fun k p => ?_,
    fun k bal => spl_rel_of_other hR (hO 165 (by decide) k) bal⟩
  dsimp only
  by_cases h0 : k = kPfl
  · subst h0
    rw [mapUpdate_self]
    constructor
    · intro h
      cases h
      exact ⟨aP', hP', hIsP', hHdrP', hLegsP'⟩
    · rintro ⟨a, ha, -, hH', hL'⟩
      obtain rfl := Option.some.inj (ha.symm.trans hP')
      cases p'
      cases p
      exact congrArg some (by
        congr 1
        · exact hHdrP'.symm.trans hH'
        · exact funext fun j => (hLegsP' j).symm.trans (hL' j))
  · rw [mapUpdate_ne _ _ h0]
    exact pfl_rel_of_other hR (Or.inl (hOth k h0)) p

/-! ## 2. Isolated Pre-Check Helpers for Op 1 & Op 2 -/

theorem createMarket_mkt_owner {progId : Pubkey} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post)
    (b : Lifecycle.CreateMarketAccs.Bundle c metas signers ix progId) {aM : ChainAcct}
    (hM : c.accts b.mktKey = some aM) : aM.owner = progId := by
  unfold handleCreateMarket at hRun
  obtain ⟨⟨_, _, _, _, _, _⟩, _, hU, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, b2, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.CreateMarketAccs.unpack_sound hB hU
  dsimp only at hRun
  svm_peel_step hRun
  obtain ⟨⟨⟩, _, h1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, rfl⟩ := b2.tx.lift_checkWritable (b2.allNonDup 0) h1
  obtain ⟨⟨⟩, _, h2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, _⟩ := b2.tx.lift_checkOwnedMagic (b2.allNonDup 0) (by decide) h2
  obtain ⟨⟨⟩, _, hCM, _⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, _, aM2, hM2, hOwn2, _⟩ := freshChecked (hCpi := defaultCpiHandler) b2.tx (b2.allNonDup 1) (by decide) hCM
  exact (Option.some.inj (hM2.symm.trans hM)) ▸ hOwn2

private theorem createMarket_birth_zeros {progId : Pubkey} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post)
    (b : Lifecycle.CreateMarketAccs.Bundle c metas signers ix progId) (hVM : SpanValid b.mktData Market.size) :
    let m := Market.read post b.mktData
    m.magic = MAGIC_MARKET ∧ m.status = STATUS_ACTIVE ∧ m.insurance = 0 ∧ m.buffer = 0 ∧
      m.totalPosPnl = 0 ∧ MktGlobalInv m := by
  obtain ⟨_, _, _, _, _, _, hParse, hBirth⟩ := AbstractCoreExactRules.handleCreateMarket_birth_rules _ _ _
    (show 400 ≤ STACK_MEM_HI.toNat by decide) (Nat.le_refl _) hRun
  obtain ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.CreateMarketAccs.unpack_sound hB hParse
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hMaxF, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hMag, hSt, hAdlL, hAdlS, -, -, -, -, -, -, hPnl, hIns, hInsF, hBuf, -⟩ := hBirth hVM
  exact ⟨hMag, hSt, hIns, hBuf, hPnl,
    hAdlL ▸ Nat.le_refl _, hAdlS ▸ Nat.le_refl _, hMaxF, Or.inr hInsF, fun _ => hInsF,
    fun h => absurd (hSt.symm.trans h) (by decide)⟩

private theorem initPortfolio_dex_ok {progId : Pubkey} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post)
    (b : Lifecycle.InitPortfolioAccs.Bundle c metas signers ix progId) :
    ∃ aD, c.accts b.dexKey = some aD ∧ IsDexAcct progId aD := by
  unfold handleInitPortfolio at hRun
  obtain ⟨⟨_, _, _, _, _⟩, _, hU, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, _, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.InitPortfolioAccs.unpack_sound hB hU
  obtain ⟨⟨⟩, _, hCD, _⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, aD, hD, hO, hS, hM, _⟩ := b.tx.lift_checkOwnedMagic (b.allNonDup 0) (by decide) hCD
  exact ⟨aD, hD, hO, hS, hM⟩

theorem createMarket_frame {progId : Pubkey} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {post : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (b : Lifecycle.CreateMarketAccs.Bundle c metas signers ix progId) {aD aM : ChainAcct}
    (hD : c.accts b.dexKey = some aD) (hDSz : aD.data.size = Dex.size.toNat)
    (hM : c.accts b.mktKey = some aM) (hMSz : aM.data.size = Market.size.toNat)
    (hFr : MemStackOr b.tx.sPre post (fun x => inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x)) :
    MemStackOr b.tx.sPre post (b.tx.inDirtyDataSlots [0, 1]) ∧
      ∀ k, k ≠ b.dexKey → k ≠ b.mktKey → AcctUntouched c (commitTx c metas signers post) k := by
  have hDirty : MemStackOr b.tx.sPre post (b.tx.inDirtyDataSlots [0, 1]) := hFr.weaken fun _ hx => by
    rcases hx with hx | hx
    · exact in_slot_dirty (b.allNonDup 0) (by simp) hD hDSz hx
    · exact in_slot_dirty (b.allNonDup 1) (by simp) hM hMSz hx
  have hAvoid : AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.dexKey ∨ k = b.mktKey)
      (b.tx.inDirtyDataSlots [0, 1]) :=
    AgaveAuto.SlotsAvoid.of_dirtyDataSlots fun ⟨idx, hlt⟩ hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hAg : AgaveAuto.AccountFrame c (commitTx c metas signers post) (fun k => k = b.dexKey ∨ k = b.mktKey) := by
    svm_agave_close
  exact ⟨hDirty, fun k h0 h1 => ⟨fun a ha =>
    let ⟨a', ha', hO, hD, _⟩ := hAg.present k a (fun h => h.elim h0 h1) ha
    ⟨a', ha', hO, hD⟩,
    fun hN a' ha' => (hAg.absent k (fun h => h.elim h0 h1) hN a' ha').2⟩⟩

/-! ## 3. Commit-Level Bridges for Op 1, Op 2, Op 3, Op 21 -/

/-- Commit-level bridge for Op 1 (`CreateMarket`). -/
theorem createMarket_commit {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hR : AbsRel progId c w) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
    ∃ kD kM d mNew,
      AbsRel progId (commitTx c metas signers post) { w with
        dex := mapUpdate w.dex kD { d with nextMarketId := d.nextMarketId + 1 }
        markets := mapUpdate w.markets kM mNew } ∧
      w.dex kD = some d ∧ w.markets kM = none ∧
      mNew.magic = MAGIC_MARKET ∧ mNew.status = STATUS_ACTIVE ∧
      mNew.insurance = 0 ∧ mNew.buffer = 0 ∧ mNew.totalPosPnl = 0 ∧ MktGlobalInv mNew := by
  obtain ⟨b, aD, aM, hD, hM, hIsD, hMSz, hMag0, hWD, hWM, hFr, hDexRd, _, hVM, _⟩ := createMarket_effect hB hRun
  obtain ⟨hDirty, hOth⟩ := createMarket_frame hB b hD hIsD.2.1 hM hMSz hFr
  obtain ⟨aD', hD'Lk, hD'Own, hD'Sz, _, hD'Rd⟩ := Dex.readBytes_commitTx b.tx rfl hDirty
    (b.allNonDup 0) hD (hIsD.2.1 ▸ Nat.le_refl _) hWD
  obtain ⟨aM', hM'Lk, hM'Own, hM'Sz, _, hM'Rd⟩ := Market.readBytes_commitTx b.tx rfl hDirty
    (b.allNonDup 1) hM (hMSz ▸ Nat.le_refl _) hWM
  have hD'RdEq : dexOf aD' = { dexOf aD with nextMarketId := (dexOf aD).nextMarketId + 1 } := hD'Rd.trans hDexRd
  have hIsD' : IsDexAcct progId aD' := ⟨hD'Own.trans hIsD.1, hD'Sz.trans hIsD.2.1, by
    change (dexOf aD').magic = MAGIC_DEX
    rw [hD'RdEq]
    exact hIsD.2.2⟩
  obtain ⟨hMMag, hMSt, hMIns, hMBuf, hMPnl, hMInv⟩ := createMarket_birth_zeros hB hRun b hVM
  have hMOwn := createMarket_mkt_owner hB hRun b hM
  change mktOf aM' = Market.read post b.mktData at hM'Rd
  have hIsM' : IsMktAcct progId aM' := ⟨hM'Own.trans hMOwn, hM'Sz.trans hMSz, by
    change (mktOf aM').magic = MAGIC_MARKET
    rw [hM'Rd]
    exact hMMag⟩
  have hNoM : w.markets b.mktKey = none := by
    cases h : w.markets b.mktKey with
    | none => rfl
    | some m =>
      obtain ⟨a, ha, hIs, _⟩ := (hR.mktRel _ m).mp h
      obtain rfl := Option.some.inj (ha.symm.trans hM)
      exact absurd (hIs.2.2.symm.trans hMag0) (by decide)
  have hR' := absRel_dexMkt_step (c' := commitTx c metas signers post) hR rfl
    hD (hIsD.2.1.trans dex_size_val) hM (hMSz.trans mkt_size_val) hD'Lk hIsD' hD'RdEq hM'Lk hIsM' rfl hOth
  exact ⟨b.dexKey, b.mktKey, dexOf aD, mktOf aM', hR', (hR.dexRel _ _).mpr ⟨aD, hD, hIsD, rfl⟩, hNoM,
    by rw [hM'Rd]
       exact hMMag,
    by rw [hM'Rd]
       exact hMSt,
    by rw [hM'Rd]
       exact hMIns,
    by rw [hM'Rd]
       exact hMBuf,
    by rw [hM'Rd]
       exact hMPnl,
    by rw [hM'Rd]
       exact hMInv⟩

/-- Commit-level bridge for Op 2 (`CreatePortfolio`). -/
theorem createPortfolio_commit {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hR : AbsRel progId c w) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
    ∃ kD kP kOwn d,
      let pNew : PortfolioState := {
        hdr := { zeroHeader with magic := MAGIC_PORTFOLIO, dex := kD, owner := kOwn }
        legs := fun _ => zeroLeg }
      AbsRel progId (commitTx c metas signers post) { w with portfolios := mapUpdate w.portfolios kP pNew } ∧
      w.dex kD = some d ∧ w.portfolios kP = none := by
  obtain ⟨⟨b, _, ⟨aP', hP'Lk, hP'Own, hP'Sz, hP'Hdr, hP'Legs⟩, _⟩, hPreAll⟩ := initPortfolio_effect hB hRun
  obtain ⟨aP, hP, hPSz, hMag0, hFr⟩ := hPreAll b
  obtain ⟨aD, hD, hIsD⟩ := initPortfolio_dex_ok hB hRun b
  have hDirty : MemStackOr b.tx.sPre post (b.tx.inDirtyDataSlots [1]) :=
    hFr.weaken fun _ hx => in_slot_dirty (b.allNonDup 1) (by simp) hP hPSz hx
  have hAvoid : AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.pflKey) (b.tx.inDirtyDataSlots [1]) :=
    AgaveAuto.SlotsAvoid.of_dirtyDataSlots fun ⟨idx, hlt⟩ hi => by
      simp only [List.mem_singleton] at hi
      subst hi
      rfl
  have hAg : AgaveAuto.AccountFrame c (commitTx c metas signers post) (fun k => k = b.pflKey) := by svm_agave_close
  have hNoP : w.portfolios b.pflKey = none := by
    cases h : w.portfolios b.pflKey with
    | none => rfl
    | some p =>
      obtain ⟨a, ha, hIs, _⟩ := (hR.pflRel _ p).mp h
      obtain rfl := Option.some.inj (ha.symm.trans hP)
      exact absurd (hIs.2.2.symm.trans hMag0) (by decide)
  have hIsP' : IsPflAcct progId aP' := ⟨hP'Own, hP'Sz, by
    unfold pflOf
    rw [hP'Hdr]⟩
  let pNew : PortfolioState := {
    hdr := { zeroHeader with magic := MAGIC_PORTFOLIO, dex := b.dexKey, owner := b.ownerKey }
    legs := fun _ => zeroLeg }
  have hR' := absRel_pfl_step (c' := commitTx c metas signers post) (p' := pNew) hR rfl
    hP (hPSz.trans (by decide)) hP'Lk hIsP' hP'Hdr (fun j => hP'Legs j.val j.isLt)
    (fun k hk => ⟨fun a ha =>
      let ⟨a', ha', hO, hD, _⟩ := hAg.present k a hk ha
      ⟨a', ha', hO, hD⟩,
      fun hN a' ha' => (hAg.absent k hk hN a' ha').2⟩)
  exact ⟨b.dexKey, b.pflKey, b.ownerKey, dexOf aD, hR', (hR.dexRel _ _).mpr ⟨aD, hD, hIsD, rfl⟩, hNoP⟩

/-- Commit-level bridge for Op 3 (`UpdateOracle`). -/
theorem updateOracle_commit {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hR : AbsRel progId c w) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
    ∃ kM m mNew,
      AbsRel progId (commitTx c metas signers post) { w with markets := mapUpdate w.markets kM mNew } ∧
      w.markets kM = some m ∧ m.status = STATUS_ACTIVE ∧ m.lastOracleSlot.toNat < w.slot ∧
      mNew.magic = MAGIC_MARKET ∧ mNew.dex = m.dex ∧ mNew.status = m.status ∧
      mNew.insurance = m.insurance ∧ mNew.buffer = m.buffer ∧ mNew.rewardAccrued = m.rewardAccrued ∧
      mNew.lastOracleSlot.toNat = w.slot ∧ mktFrozenFields mNew = mktFrozenFields m ∧
      (MktGlobalInv m → MktGlobalInv mNew) ∧ mNew.cumBadDebtPaid = m.cumBadDebtPaid := by
  have hEff := oracle_effect hB hRun
  obtain ⟨b, aM, hM, _, _, hAct, hSlotLt, _⟩ := hEff.1
  obtain ⟨hOwn, hSz, hMag, hWrt, hVM, hFr⟩ := hEff.2 b aM hM
  have hDirty : MemStackOr b.tx.sPre post (b.tx.inDirtyDataSlots [0]) :=
    hFr.weaken fun _ hx => in_slot_dirty (b.allNonDup 0) (by simp) hM hSz hx
  have hAvoid : AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.mktKey) (b.tx.inDirtyDataSlots [0]) :=
    AgaveAuto.SlotsAvoid.of_dirtyDataSlots fun ⟨idx, hlt⟩ hi => by
      simp only [List.mem_singleton] at hi
      subst hi
      rfl
  have hAg : AgaveAuto.AccountFrame c (commitTx c metas signers post) (fun k => k = b.mktKey) := by svm_agave_close
  obtain ⟨aM', hM'Lk, hM'Own, hM'Sz, _, hM'Rd⟩ := Market.readBytes_commitTx b.tx rfl hDirty
    (b.allNonDup 0) hM (hSz ▸ Nat.le_refl _) hWrt
  change mktOf aM' = Market.read post b.mktData at hM'Rd
  have hRules := oracleRules b hVM hRun
  have hPreEq : mktOf aM = Market.read b.tx.sPre b.mktData := by
    have hEq := acct_eq b.tx hM
    rw [← hEq]
    exact Market.readBytes_eq_read_pre b.tx (b.allNonDup 0) (hEq ▸ hSz ▸ Nat.le_refl _)
  have hF := hRules.2.2.2.2.2.2.2.2.2.2
  have hIsM : IsMktAcct progId aM := ⟨hOwn, hSz, hMag⟩
  have hMag' : (mktOf aM').magic = (mktOf aM).magic := by
    have h := congrArg Market.magic hF
    dsimp only at h
    rwa [← hM'Rd, ← hPreEq] at h
  have hDex' : (mktOf aM').dex = (mktOf aM).dex := by
    have h := congrArg Market.dex hF
    dsimp only at h
    rwa [← hM'Rd, ← hPreEq] at h
  have hSt' : (mktOf aM').status = (mktOf aM).status := by
    have h := congrArg Market.status hF
    dsimp only at h
    rwa [← hM'Rd, ← hPreEq] at h
  have hIns' : (mktOf aM').insurance = (mktOf aM).insurance := by
    have h := congrArg Market.insurance hF
    dsimp only at h
    rwa [← hM'Rd, ← hPreEq] at h
  have hBuf' : (mktOf aM').buffer = (mktOf aM).buffer := by
    have h := congrArg Market.buffer hF
    dsimp only at h
    rwa [← hM'Rd, ← hPreEq] at h
  have hRew' : (mktOf aM').rewardAccrued = (mktOf aM).rewardAccrued := by
    have h := congrArg Market.rewardAccrued hF
    dsimp only at h
    rwa [← hM'Rd, ← hPreEq] at h
  have hIsM' : IsMktAcct progId aM' := ⟨hM'Own.trans hOwn, hM'Sz.trans hSz, hMag'.trans hMag⟩
  have hR' := absRel_mkt_step (c' := commitTx c metas signers post) hR rfl
    hM (hSz.trans mkt_size_val) hM'Lk hIsM' rfl
    (fun k hk => ⟨fun a ha =>
      let ⟨a', ha', hO, hD, _⟩ := hAg.present k a hk ha
      ⟨a', ha', hO, hD⟩,
      fun hN a' ha' => (hAg.absent k hk hN a' ha').2⟩)
  have hFrz' : mktFrozenFields (mktOf aM') = mktFrozenFields (mktOf aM) := by
    have h := congrArg mktFrozenFields hF
    dsimp only [mktFrozenFields, mktAuthKeys, marketRules] at h ⊢
    rwa [← hM'Rd, ← hPreEq] at h
  have hInv' : MktGlobalInv (mktOf aM) → MktGlobalInv (mktOf aM') := fun hI => by
    have h := congrArg MktGlobalInv hF
    dsimp only [MktGlobalInv] at h hI ⊢
    rw [← hM'Rd, ← hPreEq] at h
    exact h.mpr hI
  have hBd' : (mktOf aM').cumBadDebtPaid = (mktOf aM).cumBadDebtPaid := by
    have h := congrArg Market.cumBadDebtPaid hF
    dsimp only at h
    rwa [← hM'Rd, ← hPreEq] at h
  exact ⟨b.mktKey, mktOf aM, mktOf aM', hR', (hR.mktRel _ _).mpr ⟨aM, hM, hIsM, rfl⟩, hAct,
    hR.slotEq ▸ UInt64.lt_iff_toNat_lt.mp hSlotLt, hIsM'.2.2, hDex', hSt', hIns', hBuf', hRew',
    by rw [hM'Rd, hRules.2.2.2.2.1, hR.slotEq]
       rfl, hFrz', hInv', hBd'⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreAdminCommit."

end Percolator.Verify.AbstractCoreAdminCommit
