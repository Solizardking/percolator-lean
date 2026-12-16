/-
  Percolator.Verify.AbstractCoreShareFrameSimple
  Derived companion share frame for the data-only Core opcodes (Issue #176).

  Ops 0 (`InitDex`), 1 (`CreateMarket`), 2 (`InitPortfolio`), 3 (`UpdateOracle`), 14 (`StartWindDown`),
  16 (`ResolveMarket`) and 22 (`SetPortfolioMatcher`) write only the data span of Core-owned accounts
  (`InitDex` also initializes its SPL vault). A data-only write keeps the
  account owner at commit (`slot_owner_eq`), every other account is framed, and the dirty accounts are
  Core-owned, so `sharesOf` is unchanged whenever Core is untracked.
-/
import Percolator.Verify.AbstractCoreShareFrame
import Percolator.Verify.AbstractSimpleSpecs
import Percolator.Verify.AbstractCore21MultiDex
import Percolator.Verify.AbstractCoreAdminCommit
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCoreShareFrameSimple

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.SimpleOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractSimpleSpecs
open Percolator.Core.Kernels.Specs Percolator.Verify.TypedSimpleWire Percolator.Verify.AbstractTradeWire1
open Percolator.Verify.AbstractTradeAndLiqSpecs Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCoreAdminBridge Percolator.Verify.AbstractCoreAdminCommit
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCompShares
open Percolator.Verify.AbstractCoreShareFrame

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {p : Pubkey}
  {post : SvmState} {track : List Pubkey}

/-- A data-only handler frame keeps the owner of every non-duplicate slot account at commit. -/
theorem slot_owner_eq {k : Nat} (b : TxSlotBundle c metas signers ix p k) {dirty : List Nat}
    (hFrame : MemStackOr b.sPre post (b.inDirtyDataSlots dirty)) {i : Fin k} (hnd : b.nonDup i = true)
    {old a' : ChainAcct} (hOld : c.accts (b.key i) = some old)
    (hNew : (commitTx c metas signers post).accts (b.key i) = some a') : a'.owner = old.owner := by
  by_cases hW : metaIsWritable metas (b.key i) = true
  · obtain ⟨a2, h2, hO, _⟩ := b.commitTx_dirty_readback_of_dataWrites rfl hFrame hnd hOld hW
    obtain rfl := Option.some.inj (hNew.symm.trans h2)
    exact hO
  · have hEq := commitTx_not_writable_eq c metas signers post (Bool.eq_false_iff.mpr hW)
    obtain rfl := Option.some.inj ((hEq ▸ hNew).symm.trans hOld)
    rfl

/-- A dirty slot whose pre-state account is untracked holds no share record before or after. -/
theorem slot_none {k : Nat} (b : TxSlotBundle c metas signers ix p k) {dirty : List Nat}
    (hFrame : MemStackOr b.sPre post (b.inDirtyDataSlots dirty)) {i : Fin k} (hnd : b.nonDup i = true)
    {old : ChainAcct} (hOld : c.accts (b.key i) = some old) (hOwn : old.owner ∉ track) :
    sharesOf track c (b.key i) = none ∧ sharesOf track (commitTx c metas signers post) (b.key i) = none :=
  ⟨sharesOf_none_of_owner fun _ ha => Option.some.inj (ha.symm.trans hOld) ▸ hOwn,
    sharesOf_none_of_owner fun _ ha' => slot_owner_eq b hFrame hnd hOld ha' ▸ hOwn⟩

theorem updateOracle_sharesFrame (hC : p ∉ track) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () post) :
    sharesOf track (commitTx c metas signers post) = sharesOf track c := by
  have hEff := oracle_effect hB hRun
  obtain ⟨b, aM, hM, _⟩ := hEff.1
  obtain ⟨hOwn, hSz, _, _, _, hFr⟩ := hEff.2 b aM hM
  have hDirty : MemStackOr b.tx.sPre post (b.tx.inDirtyDataSlots [0]) :=
    hFr.weaken fun _ hx => in_slot_dirty (b.allNonDup 0) (by simp) hM hSz hx
  have hAvoid : AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.mktKey) (b.tx.inDirtyDataSlots [0]) :=
    AgaveAuto.SlotsAvoid.of_dirtyDataSlots fun ⟨_, _⟩ hi => by
      simp only [List.mem_singleton] at hi
      subst hi
      rfl
  have hN := slot_none b.tx hDirty (b.allNonDup 0) hM (hOwn ▸ hC)
  exact sharesOf_eq_of_accountFrame (AgaveAuto.accountFrame_of_avoid hB rfl hDirty hAvoid)
    (fun k hk => hk ▸ hN.1) (fun k hk => hk ▸ hN.2)

theorem setPortfolioMatcher_sharesFrame (hC : p ∉ track) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () post) :
    sharesOf track (commitTx c metas signers post) = sharesOf track c := by
  obtain ⟨⟨b, _⟩, hExtra⟩ := setPortfolioMatcher_effect hB hRun
  obtain ⟨old, hold, hOwn, hSz, _, hMem⟩ := hExtra b
  have hSz0 : (b.tx.acct 0).data.size = PflOff.size.toNat :=
    (congrArg (fun a => a.data.size) (AgaveAuto.acctOrEmpty_eq_of_lookup hold)).trans hSz
  have hDirty : MemStackOr b.tx.sPre post (b.tx.inDirtyDataSlots [0]) :=
    hMem.weaken fun x h => ⟨0, by simp, b.allNonDup 0,
      ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left
        (Nat.le_trans (Nat.le_of_eq hSz0.symm) (Nat.le_add_right _ _)) _)⟩⟩
  have hAvoid : AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.pflKey) (b.tx.inDirtyDataSlots [0]) :=
    AgaveAuto.SlotsAvoid.of_dirtyDataSlots fun ⟨idx, hlt⟩ _ => by
      match idx, hlt with
      | 0, _ => exact rfl
  have hN := slot_none b.tx hDirty (b.allNonDup 0) hold (hOwn ▸ hC)
  exact sharesOf_eq_of_accountFrame (AgaveAuto.accountFrame_of_avoid hB rfl hDirty hAvoid)
    (fun k hk => hk ▸ hN.1) (fun k hk => hk ▸ hN.2)

theorem startWindDown_sharesFrame (hC : p ∉ track) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () post) :
    sharesOf track (commitTx c metas signers post) = sharesOf track c := by
  obtain ⟨⟨b, _⟩, hMemAll⟩ := startWindDown_effect hB hRun
  have hSz0 : (b.tx.acct 0).data.size = Market.size.toNat :=
    (congrArg (·.data.size) (AgaveAuto.acctOrEmpty_eq_of_lookup b.mkt_some)).trans b.mkt_size
  have hDirty : MemStackOr b.tx.sPre post (b.tx.inDirtyDataSlots [0]) :=
    (hMemAll b).weaken fun _ h => ⟨0, by simp, b.allNonDup 0,
      ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left
        (Nat.le_trans (Nat.le_of_eq hSz0.symm) (Nat.le_add_right _ _)) _)⟩⟩
  have hAvoid : AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.mktKey) (b.tx.inDirtyDataSlots [0]) :=
    AgaveAuto.SlotsAvoid.of_dirtyDataSlots fun ⟨idx, hlt⟩ _ => by
      match idx, hlt with
      | 0, _ => exact rfl
  have hN := slot_none b.tx hDirty (b.allNonDup 0) b.mkt_some (b.mkt_owner ▸ hC)
  exact sharesOf_eq_of_accountFrame (AgaveAuto.accountFrame_of_avoid hB rfl hDirty hAvoid)
    (fun k hk => hk ▸ hN.1) (fun k hk => hk ▸ hN.2)

theorem resolveMarket_sharesFrame (hC : p ∉ track) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () post) :
    sharesOf track (commitTx c metas signers post) = sharesOf track c := by
  obtain ⟨_, ⟨b, _, _, _, hd, hm, hIsD, hIsM, _, pf, hFr, _, _, hSweep⟩⟩ := resolveMarket_effect hB hRun
  have hMem : MemStackOr b.tx.sPre post (fun x => inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x) :=
    (hFr.weaken fun _ => Or.inr).trans_same ((sweepResolvedDust_frame pf hSweep).weaken fun _ h =>
      h.imp (inFieldSpans_inSpan pf.vd (by decide)) (inFieldSpans_inSpan pf.vm (by decide)))
  have hSz0 : (b.tx.acct 0).data.size = Dex.size.toNat :=
    (congrArg (·.data.size) (AgaveAuto.acctOrEmpty_eq_of_lookup hd)).trans hIsD.2.1
  have hSz1 : (b.tx.acct 1).data.size = Market.size.toNat :=
    (congrArg (·.data.size) (AgaveAuto.acctOrEmpty_eq_of_lookup hm)).trans hIsM.2.1
  have hDirty : MemStackOr b.tx.sPre post (b.tx.inDirtyDataSlots [0, 1]) :=
    hMem.weaken fun _ hx => hx.elim
      (fun h => ⟨0, by simp, b.allNonDup 0, ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left
        (Nat.le_trans (Nat.le_of_eq hSz0.symm) (Nat.le_add_right _ _)) _)⟩⟩)
      (fun h => ⟨1, by simp, b.allNonDup 1, ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left
        (Nat.le_trans (Nat.le_of_eq hSz1.symm) (Nat.le_add_right _ _)) _)⟩⟩)
  have hAvoid : AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.dexKey ∨ k = b.mktKey)
      (b.tx.inDirtyDataSlots [0, 1]) :=
    AgaveAuto.SlotsAvoid.of_dirtyDataSlots fun ⟨idx, hlt⟩ _ =>
      match idx, hlt with | 0, _ => Or.inl rfl | 1, _ => Or.inr rfl
  have hN0 := slot_none b.tx hDirty (b.allNonDup 0) hd (hIsD.1 ▸ hC)
  have hN1 := slot_none b.tx hDirty (b.allNonDup 1) hm (hIsM.1 ▸ hC)
  exact sharesOf_eq_of_accountFrame (AgaveAuto.accountFrame_of_avoid hB rfl hDirty hAvoid)
    (fun k hk => hk.elim (fun h => h ▸ hN0.1) (fun h => h ▸ hN1.1))
    (fun k hk => hk.elim (fun h => h ▸ hN0.2) (fun h => h ▸ hN1.2))

theorem initPortfolio_sharesFrame (hC : p ∉ track) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () post) :
    sharesOf track (commitTx c metas signers post) = sharesOf track c := by
  obtain ⟨⟨b, _, ⟨a', ha', hOwn', _⟩, _⟩, hPreAll⟩ := initPortfolio_effect hB hRun
  obtain ⟨aP, hP, hPSz, _, hFr⟩ := hPreAll b
  have hDirty : MemStackOr b.tx.sPre post (b.tx.inDirtyDataSlots [1]) :=
    hFr.weaken fun _ hx => in_slot_dirty (b.allNonDup 1) (by simp) hP hPSz hx
  have hAvoid : AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.pflKey) (b.tx.inDirtyDataSlots [1]) :=
    AgaveAuto.SlotsAvoid.of_dirtyDataSlots fun ⟨_, _⟩ hi => by
      simp only [List.mem_singleton] at hi
      subst hi
      rfl
  have hOwnP : aP.owner = p := (slot_owner_eq b.tx hDirty (b.allNonDup 1) hP ha').symm.trans hOwn'
  have hN := slot_none b.tx hDirty (b.allNonDup 1) hP (hOwnP ▸ hC)
  exact sharesOf_eq_of_accountFrame (AgaveAuto.accountFrame_of_avoid hB rfl hDirty hAvoid)
    (fun k hk => hk ▸ hN.1) (fun k hk => hk ▸ hN.2)

theorem initDex_sharesFrame (hSep : CoreSep p track) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleInitDex ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () post) :
    sharesOf track (commitTx c metas signers post) = sharesOf track c := by
  obtain ⟨kD, kV, _, old, aD', aV', _, _, _, _, hOld, _, hMag0, hV0, hD', hIsD', _, hV', hVInit, _, hOth⟩ :=
    initDex_commit_spl hB hRun
  refine sharesOf_eq_of_dirty (D := fun k => k = kD ∨ k = kV)
    (fun k hk => hOth k (fun h => hk (Or.inl h)) (fun h => hk (Or.inr h))) (fun k hk => ?_) (fun k hk => ?_)
  · rcases hk with rfl | rfl
    · simp only [sharesOf, hOld, Option.bind_some]
      exact shareRecOf_none_of_magic (hMag0 ▸ by decide) (hMag0 ▸ by decide) (hMag0 ▸ by decide)
        (hMag0 ▸ by decide)
    · unfold sharesOf
      cases hLk : c.accts k with
      | none => rfl
      | some a => exact shareRecOf_empty (hV0 a hLk)
  · rcases hk with rfl | rfl
    · exact sharesOf_none_of_owner fun a ha => Option.some.inj (ha.symm.trans hD') ▸ hIsD'.1 ▸ hSep.1
    · exact sharesOf_none_of_owner fun a ha => Option.some.inj (ha.symm.trans hV') ▸ hVInit.1 ▸ hSep.2.1

theorem createMarket_sharesFrame (hC : p ∉ track) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () post) :
    sharesOf track (commitTx c metas signers post) = sharesOf track c := by
  obtain ⟨b, aD, aM, hD, hM, hIsD, hMSz, _, _, _, hFr, _⟩ := createMarket_effect hB hRun
  obtain ⟨hDirty, hOth⟩ := createMarket_frame hB b hD hIsD.2.1 hM hMSz hFr
  have hN0 := slot_none b.tx hDirty (b.allNonDup 0) hD (hIsD.1 ▸ hC)
  have hN1 := slot_none b.tx hDirty (b.allNonDup 1) hM (createMarket_mkt_owner hB hRun b hM ▸ hC)
  exact sharesOf_eq_of_dirty (D := fun k => k = b.dexKey ∨ k = b.mktKey)
    (fun k hk => hOth k (fun h => hk (Or.inl h)) (fun h => hk (Or.inr h)))
    (fun k hk => hk.elim (fun h => h ▸ hN0.1) (fun h => h ▸ hN1.1))
    (fun k hk => hk.elim (fun h => h ▸ hN0.2) (fun h => h ▸ hN1.2))

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreShareFrameSimple."
end Percolator.Verify.AbstractCoreShareFrameSimple
