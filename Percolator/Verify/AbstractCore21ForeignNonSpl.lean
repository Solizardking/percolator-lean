/-
  Percolator.Verify.AbstractCore21ForeignNonSpl
  Unconditional `ConcreteForeignVaultFrame` discharge for ALL 10 non-SPL Core14 & Trade
  compiled steps (`Op 0/1/2/3/10/11/14/16/17/23`) from `SingleDexHasVaultSpl`.
-/
import Percolator.Verify.AbstractCore21MultiDex
import Percolator.Verify.AbstractSimpleSpecs
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCore21ForeignNonSpl

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.SimpleOps Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractSimpleSpecs
open Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedSimpleWire Percolator.Verify.AbstractTradeWire1
open Percolator.Verify.AbstractTradeAndLiqSpecs
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCoreStep Percolator.Verify.AbstractCorePoolOps
open Percolator.Verify.AbstractCoreAdminOps Percolator.Verify.AbstractCoreAdminBridge
open Percolator.Verify.AbstractCoreAdminCommit Percolator.Verify.AbstractCoreOp17
open Percolator.Verify.AbstractCoreOp10Op11 Percolator.Verify.AbstractCoreOp23
open Percolator.Verify.AbstractCoreTradeOps Percolator.Verify.AbstractCore21MultiDex

theorem noSpl_of_acct {c : AccountDb} {k : Pubkey} {a : ChainAcct}
    (ha : c.accts k = some a) (hNe : a.data.size ≠ 165)
    (v : ChainAcct) (hv : c.accts k = some v) (hvSpl : v.isInitSplTokenV1) : False :=
  hNe ((Option.some.inj (ha.symm.trans hv)) ▸ hvSpl.2.1)

theorem initDex_foreignVaultFrame {progId dexKey : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hVSpl : SingleDexHasVaultSpl progId c dexKey) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleInitDex ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  obtain ⟨kD, kV, _, _, _, _, _, _, _, _, hOld, hSz, _, hV0, _, _, _, _, _, _, hOth⟩ :=
    initDex_commit_spl hB hRun
  refine concreteForeignVaultFrame_of_splSize_frame (dirty := fun k => k = kD ∨ k = kV) hVSpl
    (fun k hk => hOth k (fun h => hk (Or.inl h)) (fun h => hk (Or.inr h))) fun k hk => ?_
  rcases hk with rfl | rfl
  · exact noSpl_of_acct hOld (hSz ▸ by decide)
  · exact fun v hv hvSpl => absurd ((hV0 v hv).symm.trans hvSpl.2.1) (by decide)

theorem createMarket_foreignVaultFrame {progId dexKey : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hVSpl : SingleDexHasVaultSpl progId c dexKey) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  obtain ⟨b, aD, aM, hD, hM, hIsD, hMSz, _, _, _, hFr, _⟩ := createMarket_effect hB hRun
  obtain ⟨_, hOth⟩ := createMarket_frame hB b hD hIsD.2.1 hM hMSz hFr
  refine concreteForeignVaultFrame_of_splSize_frame (dirty := fun k => k = b.dexKey ∨ k = b.mktKey)
    hVSpl (fun k hk => hOth k (fun h => hk (Or.inl h)) (fun h => hk (Or.inr h))) fun k hk => ?_
  rcases hk with rfl | rfl
  · exact noSpl_of_acct hD (hIsD.2.1 ▸ by decide)
  · exact noSpl_of_acct hM (hMSz ▸ by decide)

theorem initPortfolio_foreignVaultFrame {progId dexKey : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hVSpl : SingleDexHasVaultSpl progId c dexKey) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  obtain ⟨⟨b, _⟩, hPreAll⟩ := initPortfolio_effect hB hRun
  obtain ⟨aP, hP, hPSz, _, hFr⟩ := hPreAll b
  have hDirty : MemStackOr b.tx.sPre post (b.tx.inDirtyDataSlots [1]) :=
    hFr.weaken fun _ hx => in_slot_dirty (b.allNonDup 1) (by simp) hP hPSz hx
  have hAvoid : AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.pflKey) (b.tx.inDirtyDataSlots [1]) :=
    AgaveAuto.SlotsAvoid.of_dirtyDataSlots fun ⟨_, _⟩ hi => by
      simp only [List.mem_singleton] at hi
      subst hi
      rfl
  exact concreteForeignVaultFrame_of_accountFrame
    (AgaveAuto.accountFrame_of_avoid hB rfl hDirty hAvoid) fun dA hCA hIsA _ hEq => by
      obtain ⟨vA, hvLk, hvSpl⟩ := hVSpl dA hCA hIsA
      exact noSpl_of_acct hP (hPSz ▸ by decide) vA (hEq ▸ hvLk) hvSpl

theorem updateOracle_foreignVaultFrame {progId dexKey : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hVSpl : SingleDexHasVaultSpl progId c dexKey) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  have hEff := oracle_effect hB hRun
  obtain ⟨b, aM, hM, _⟩ := hEff.1
  obtain ⟨_, hSz, _, _, _, hFr⟩ := hEff.2 b aM hM
  have hDirty : MemStackOr b.tx.sPre post (b.tx.inDirtyDataSlots [0]) :=
    hFr.weaken fun _ hx => in_slot_dirty (b.allNonDup 0) (by simp) hM hSz hx
  have hAvoid : AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.mktKey) (b.tx.inDirtyDataSlots [0]) :=
    AgaveAuto.SlotsAvoid.of_dirtyDataSlots fun ⟨_, _⟩ hi => by
      simp only [List.mem_singleton] at hi
      subst hi
      rfl
  exact concreteForeignVaultFrame_of_accountFrame
    (AgaveAuto.accountFrame_of_avoid hB rfl hDirty hAvoid) fun dA hCA hIsA _ hEq => by
      obtain ⟨vA, hvLk, hvSpl⟩ := hVSpl dA hCA hIsA
      exact noSpl_of_acct hM (hSz ▸ by decide) vA (hEq ▸ hvLk) hvSpl

theorem startWindDown_foreignVaultFrame {progId dexKey : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hVSpl : SingleDexHasVaultSpl progId c dexKey) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  obtain ⟨⟨b, _⟩, hMemAll⟩ := startWindDown_effect hB hRun
  have hSz0 : (b.tx.acct 0).data.size = Market.size.toNat :=
    (congrArg (·.data.size) (AgaveAuto.acctOrEmpty_eq_of_lookup b.mkt_some)).trans b.mkt_size
  have hFrame : MemStackOr b.tx.sPre post (b.tx.inDirtyDataSlots [0]) :=
    (hMemAll b).weaken fun _ h => ⟨0, by simp, b.allNonDup 0,
      ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left
        (Nat.le_trans (Nat.le_of_eq hSz0.symm) (Nat.le_add_right _ _)) _)⟩⟩
  have hAvoid : AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.mktKey) (b.tx.inDirtyDataSlots [0]) :=
    AgaveAuto.SlotsAvoid.of_dirtyDataSlots fun ⟨idx, hlt⟩ _ => by
      match idx, hlt with
      | 0, _ => exact rfl
  exact concreteForeignVaultFrame_of_accountFrame
    (AgaveAuto.accountFrame_of_avoid hB rfl hFrame hAvoid) fun dA hCA hIsA _ hEq => by
      obtain ⟨vA, hvLk, hvSpl⟩ := hVSpl dA hCA hIsA
      rw [hEq] at hvLk
      exact noSpl_of_acct b.mkt_some (b.mkt_size ▸ by decide) vA hvLk hvSpl

theorem resolveMarket_foreignVaultFrame {progId dexKey : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hVSpl : SingleDexHasVaultSpl progId c dexKey) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  obtain ⟨_, ⟨b, _, _, _, hd, hm, hIsD, hIsM, _, pf, hFr, _, _, hSweep⟩⟩ := resolveMarket_effect hB hRun
  have hMem : MemStackOr b.tx.sPre post (fun x => inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x) :=
    (hFr.weaken fun _ => Or.inr).trans_same ((sweepResolvedDust_frame pf hSweep).weaken fun _ h =>
      h.imp (inFieldSpans_inSpan pf.vd (by decide)) (inFieldSpans_inSpan pf.vm (by decide)))
  have hSz0 : (b.tx.acct 0).data.size = Dex.size.toNat :=
    (congrArg (·.data.size) (AgaveAuto.acctOrEmpty_eq_of_lookup hd)).trans hIsD.2.1
  have hSz1 : (b.tx.acct 1).data.size = Market.size.toNat :=
    (congrArg (·.data.size) (AgaveAuto.acctOrEmpty_eq_of_lookup hm)).trans hIsM.2.1
  have hFrame : MemStackOr b.tx.sPre post (b.tx.inDirtyDataSlots [0, 1]) :=
    hMem.weaken fun _ hx => hx.elim
      (fun h => ⟨0, by simp, b.allNonDup 0, ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left
        (Nat.le_trans (Nat.le_of_eq hSz0.symm) (Nat.le_add_right _ _)) _)⟩⟩)
      (fun h => ⟨1, by simp, b.allNonDup 1, ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left
        (Nat.le_trans (Nat.le_of_eq hSz1.symm) (Nat.le_add_right _ _)) _)⟩⟩)
  have hAvoid : AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.dexKey ∨ k = b.mktKey)
      (b.tx.inDirtyDataSlots [0, 1]) :=
    AgaveAuto.SlotsAvoid.of_dirtyDataSlots fun ⟨idx, hlt⟩ _ =>
      match idx, hlt with | 0, _ => Or.inl rfl | 1, _ => Or.inr rfl
  exact concreteForeignVaultFrame_of_accountFrame
    (AgaveAuto.accountFrame_of_avoid hB rfl hFrame hAvoid) fun dA hCA hIsA _ hOr => by
      obtain ⟨vA, hvLk, hvSpl⟩ := hVSpl dA hCA hIsA
      rcases hOr with hEq | hEq
      · exact noSpl_of_acct hd (hIsD.2.1 ▸ by decide) vA (hEq ▸ hvLk) hvSpl
      · exact noSpl_of_acct hm (hIsM.2.1 ▸ by decide) vA (hEq ▸ hvLk) hvSpl

theorem claimResolved_foreignVaultFrame {progId dexKey : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hR : AbsRel progId c w) (hVSpl : SingleDexHasVaultSpl progId c dexKey) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleClaimResolved ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  obtain ⟨kD, kM, kP, _, _, d, m, p, _, _, _, hR', hD, hM, hP, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hOth⟩ :=
    claim_resolved_commit_effect hR hB hRun
  refine concreteForeignVaultFrame_of_splSize_frame (dirty := fun k => k = kD ∨ k = kM ∨ k = kP) hVSpl
    (fun k hk => hOth k (fun h => hk (Or.inl h)) (fun h => hk (Or.inr (Or.inl h)))
      (fun h => hk (Or.inr (Or.inr h)))) fun k hk => by
    rcases hk with rfl | rfl | rfl
    · obtain ⟨a, ha, hIs, _⟩ := (hR.dexRel k d).mp hD
      exact noSpl_of_acct ha (hIs.2.1 ▸ by decide)
    · obtain ⟨a, ha, hIs, _⟩ := (hR.mktRel k m).mp hM
      exact noSpl_of_acct ha (hIs.2.1 ▸ by decide)
    · obtain ⟨a, ha, hIs, _⟩ := (hR.pflRel k p).mp hP
      exact noSpl_of_acct ha (hIs.2.1 ▸ by decide)

theorem refreshLeg_foreignVaultFrame {progId dexKey : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hR : AbsRel progId c w) (hVSpl : SingleDexHasVaultSpl progId c dexKey) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleRefreshLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  obtain ⟨kD, kM, kP, d, _, m, _, p, _, _, hD, hM, hP, _, _, _, _, _, _, _, _, hOth⟩ :=
    refresh_commit_effect hR hB hRun
  refine concreteForeignVaultFrame_of_splSize_frame (dirty := fun k => k = kD ∨ k = kM ∨ k = kP) hVSpl
    (fun k hk => hOth k (fun h => hk (Or.inl h)) (fun h => hk (Or.inr (Or.inl h)))
      (fun h => hk (Or.inr (Or.inr h)))) fun k hk => by
    rcases hk with rfl | rfl | rfl
    · obtain ⟨a, ha, hIs, _⟩ := (hR.dexRel k d).mp hD
      exact noSpl_of_acct ha (hIs.2.1 ▸ by decide)
    · obtain ⟨a, ha, hIs, _⟩ := (hR.mktRel k m).mp hM
      exact noSpl_of_acct ha (hIs.2.1 ▸ by decide)
    · obtain ⟨a, ha, hIs, _⟩ := (hR.pflRel k p).mp hP
      exact noSpl_of_acct ha (hIs.2.1 ▸ by decide)

theorem trade_foreignVaultFrame {progId dexKey : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hR : AbsRel progId c w) (hVSpl : SingleDexHasVaultSpl progId c dexKey) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  obtain ⟨kD, kM, kL, kS, d, _, m, _, pL, _, pS, _, _, hD, hM, hL, hS, _, _, _, _, _, _, _, _, _, _, hOth⟩ :=
    trade_commit_effect hR hB hRun
  refine concreteForeignVaultFrame_of_splSize_frame (dirty := fun k => k = kD ∨ k = kM ∨ k = kL ∨ k = kS) hVSpl
    (fun k hk => hOth k (fun h => hk (Or.inl h)) (fun h => hk (Or.inr (Or.inl h)))
      (fun h => hk (Or.inr (Or.inr (Or.inl h)))) (fun h => hk (Or.inr (Or.inr (Or.inr h))))) fun k hk => by
    rcases hk with rfl | rfl | rfl | rfl
    · obtain ⟨a, ha, hIs, _⟩ := (hR.dexRel k d).mp hD
      exact noSpl_of_acct ha (hIs.2.1 ▸ by decide)
    · obtain ⟨a, ha, hIs, _⟩ := (hR.mktRel k m).mp hM
      exact noSpl_of_acct ha (hIs.2.1 ▸ by decide)
    · obtain ⟨a, ha, hIs, _⟩ := (hR.pflRel k pL).mp hL
      exact noSpl_of_acct ha (hIs.2.1 ▸ by decide)
    · obtain ⟨a, ha, hIs, _⟩ := (hR.pflRel k pS).mp hS
      exact noSpl_of_acct ha (hIs.2.1 ▸ by decide)

theorem tradeWithMatcher_foreignVaultFrame {progId dexKey : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hR : AbsRel progId c w) (hVSpl : SingleDexHasVaultSpl progId c dexKey)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := by
  obtain ⟨kD, kT, kL, kC, mktUpds, d, _, pT, _, pL, _, _, _, hD, hT, hL, _, _, _, hCNone, _, _, _, _, _, _,
    hMkts, hOth, _⟩ := matcher_commit_effect hR hB hPol hRun
  refine concreteForeignVaultFrame_of_splSize_frame
    (dirty := fun k => k = kD ∨ k = kT ∨ k = kL ∨ k = kC ∨ ∃ kv ∈ mktUpds, kv.1 = k) hVSpl
    (fun k hk => hOth k (fun h => hk (Or.inl h)) (fun h => hk (Or.inr (Or.inl h)))
      (fun h => hk (Or.inr (Or.inr (Or.inl h)))) (fun h => hk (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      (fun kv hkv hEq => hk (Or.inr (Or.inr (Or.inr (Or.inr ⟨kv, hkv, hEq⟩)))))) fun k hk => by
    rcases hk with rfl | rfl | rfl | rfl | ⟨kv, hkv, rfl⟩
    · obtain ⟨a, ha, hIs, _⟩ := (hR.dexRel k d).mp hD
      exact noSpl_of_acct ha (hIs.2.1 ▸ by decide)
    · obtain ⟨a, ha, hIs, _⟩ := (hR.pflRel k pT).mp hT
      exact noSpl_of_acct ha (hIs.2.1 ▸ by decide)
    · obtain ⟨a, ha, hIs, _⟩ := (hR.pflRel k pL).mp hL
      exact noSpl_of_acct ha (hIs.2.1 ▸ by decide)
    · exact fun v hv hvSpl => absurd ((hR.splRel k v.splAmount.toNat).mpr ⟨v, hv, hvSpl, rfl⟩)
        (by simp [hCNone])
    · obtain ⟨m, hM, _⟩ := hMkts kv hkv
      obtain ⟨a, ha, hIs, _⟩ := (hR.mktRel kv.1 m).mp hM
      exact noSpl_of_acct ha (hIs.2.1 ▸ by decide)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCore21ForeignNonSpl."

end Percolator.Verify.AbstractCore21ForeignNonSpl
