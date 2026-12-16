import Percolator.Verify.AbstractOracleLinkedCaller
import Percolator.Verify.AbstractOracleLinkedReplay
import Percolator.Verify.AbstractOracleLinkedCommit
import Percolator.Verify.AbstractOracleLinkedCore
import LeanSVM.Verify.Hygiene

/-!
Compiled `OracleAdapter` Op 1 (`Crank`) with its linked Core Op 4 `UpdateOracle` CPI, refined to the exact
top-level `AbstractAdminStep` over `AbsRel` (Issue #176).

The handler run is on `serializeLinkedCoreTx` under the clock-carrying linked Core handler
`linkedCoreClock coreId c`, so the Core callee reads the caller's Clock and `UpdateOracle` can succeed. No
snapshot, postcondition or CPI wire fact is assumed. Every feed format, the hybrid fallback, the EWMA arm
and the optional quote leg are covered. The premises on the pre-state are static: the adapter program is
neither the Core program nor the SPL Token program, and the invoked Core program key sits at account 4.
-/
namespace Percolator.Verify.AbstractOracleLinked

open LeanSVM LeanSVM.Verify LeanSVM.Verify.AgaveAuto LeanSVM.Verify.CpiInvokeAuto
open Percolator OracleAdapter Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractCoreAdminOps
open Percolator.Verify.AbstractAuthenticCoreReplayPrims Percolator.Verify.AbstractLinkedCoreClock
open Percolator.Verify.AbstractOracleLinkedSlots Percolator.Verify.AbstractOracleLinkedCaller
open Percolator.Verify.AbstractOracleLinkedReplay Percolator.Verify.AbstractOracleLinkedCommit
open Percolator.Verify.AbstractOracleLinkedCore

private theorem rel_one {α : Type} {c c' : AccountDb} {k0 : Pubkey} {Q : ChainAcct → α → Prop}
    {m : Pubkey → Option α} (hRel : ∀ k v, m k = some v ↔ ∃ a, c.accts k = some a ∧ Q a v)
    (hNo : (∀ a v, c.accts k0 = some a → ¬ Q a v) ∧ (∀ a v, c'.accts k0 = some a → ¬ Q a v))
    (hU : ∀ k, k ≠ k0 → ∀ v, m k = some v ↔ ∃ a, c'.accts k = some a ∧ Q a v) :
    ∀ k v, m k = some v ↔ ∃ a, c'.accts k = some a ∧ Q a v := fun k v => by
  by_cases h : k = k0
  · subst h
    exact (hRel k v).trans ⟨fun ⟨a, ha, hQ⟩ => absurd hQ (hNo.1 a v ha),
      fun ⟨a, ha, hQ⟩ => absurd hQ (hNo.2 a v ha)⟩
  · exact hU k h v

/-- `AbsRel` is insensitive to one account that is owned by a program other than Core and SPL Token on both
    sides, when every other account keeps its owner and data (or is created empty). -/
theorem absRel_except_foreign {coreId modId : Pubkey} {c c' : AccountDb} {w : AbstractWorld} {k0 : Pubkey}
    (hR : AbsRel coreId c w) (hSlot : c'.slot = c.slot) (hNeCore : modId ≠ coreId)
    (hNeSpl : modId ≠ splTokenProgId)
    (hOwn : (∀ a, c.accts k0 = some a → a.owner = modId) ∧ (∀ a, c'.accts k0 = some a → a.owner = modId))
    (hPres : ∀ k, k ≠ k0 →
      (∀ x, c.accts k = some x → ∃ x', c'.accts k = some x' ∧ x'.owner = x.owner ∧ x'.data = x.data) ∧
      (c.accts k = none → ∀ x', c'.accts k = some x' → x'.data.size = 0)) :
    AbsRel coreId c' w :=
  ⟨hR.slotEq.trans (congrArg UInt64.toNat hSlot.symm),
    rel_one hR.dexRel ⟨fun a _ ha hQ => hNeCore ((hOwn.1 a ha).symm.trans hQ.1.1),
        fun a _ ha hQ => hNeCore ((hOwn.2 a ha).symm.trans hQ.1.1)⟩
      (fun k hk => dex_unchanged_at hR (hPres k hk).1 (hPres k hk).2),
    rel_one hR.mktRel ⟨fun a _ ha hQ => hNeCore ((hOwn.1 a ha).symm.trans hQ.1.1),
        fun a _ ha hQ => hNeCore ((hOwn.2 a ha).symm.trans hQ.1.1)⟩
      (fun k hk => mkt_unchanged_at hR (hPres k hk).1 (hPres k hk).2),
    rel_one hR.pflRel ⟨fun a _ ha hQ => hNeCore ((hOwn.1 a ha).symm.trans hQ.1.1),
        fun a _ ha hQ => hNeCore ((hOwn.2 a ha).symm.trans hQ.1.1)⟩
      (fun k hk => pfl_unchanged_at hR (hPres k hk).1 (hPres k hk).2),
    rel_one hR.splRel ⟨fun a _ ha hQ => hNeSpl ((hOwn.1 a ha).symm.trans hQ.1.1),
        fun a _ ha hQ => hNeSpl ((hOwn.2 a ha).symm.trans hQ.1.1)⟩
      (fun k hk => spl_unchanged_at hR (hPres k hk).1 (hPres k hk).2)⟩

/-- **Linked oracle crank, full export.** Besides the Core step of `oracle_crank_linked_core_refines`: every
    key other than the adapter (account 0) and the market (account 1) keeps its owner, data and executable
    flag, the adapter is owned by the adapter program before and after, and the market by Core. -/
theorem oracle_crank_linked_full {coreId adpId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hR : AbsRel coreId c w) (bounds : AgaveTxBounds c metas sg ix)
    (hNeCore : adpId ≠ coreId) (hNeSpl : adpId ≠ splTokenProgId)
    (hCore4 : metaKeyOrZero metas 4 = coreId)
    (hRun : handleCrank ACC_MEM_LO
      (serializeLinkedCoreTx coreId c metas sg ix adpId (linkedCoreClock coreId c)) = .ok () post) :
    ∃ (hLen : 5 ≤ metas.length) (w' : AbstractWorld),
      AbsRel coreId (commitTx c metas sg post) w' ∧ AbstractAdminStep w w' ∧
      AccountFrame c (commitTx c metas sg post)
        (fun key => key = (metas[0]'(by omega)).key ∨ key = (metas[1]'(by omega)).key) ∧
      (∀ a, c.accts (metas[0]'(by omega)).key = some a → a.owner = adpId) ∧
      (∀ a, (commitTx c metas sg post).accts (metas[0]'(by omega)).key = some a → a.owner = adpId) ∧
      (∀ a, c.accts (metas[1]'(by omega)).key = some a → a.owner = coreId) ∧
      (∀ a, (commitTx c metas sg post).accts (metas[1]'(by omega)).key = some a → a.owner = coreId) := by
  obtain ⟨hLen, sP, v, sQ, call, dp, hNd, hOwn0, hClean, hHi, hDp, wire, hVC, hVL, hVT, hVP, hOp, sys, hPost⟩ :=
    crank_linked_caller bounds hRun
  have hCoreKey : (metas[4]'(by omega)).key = coreId := by
    have h4 : metaKeyOrZero metas 4 = (metas[4]'(by omega)).key := by
      simp [metaKeyOrZero, List.getElem?_eq_getElem (show 4 < metas.length by omega)]
    exact h4.symm.trans hCore4
  obtain ⟨hNe13, hAgB, hRes, hInfosEq, hWr0, hWr1, hSpecsEq, cs, cs', hStateEq, hvCs, hOpCs, hDisp, hEndMem⟩ :=
    orc_marshal bounds hLen hNd hClean hHi hDp wire hCoreKey hVC hVL hVT sys
  obtain ⟨t2, w', hMem2, hR2, hStep, h0, hLenA, hSzM, hOwnM, hOwnM'⟩ :=
    orc_callee_refines hR hAgB hStateEq hvCs (hOpCs.trans hOp) hDisp
  have hAg1 := clean_slot bounds hClean (j := 1) (by omega) (by decide) (hNd 1) (hNd 0)
  have hSL : (txAccSpecs c metas sg).length = metas.length := txAccSpecs_length c metas sg
  have hSz1 : (c.acctOrEmpty (metas[1]'(by omega)).key).data.size =
      ((txAccSpecs c metas sg)[1]'(by omega)).dataLen.toNat := hAg1.2.2.2.1
  have hLens : t2.readU64 (accPtr ACC_MEM_LO (txAccSpecs c
        [⟨(metas[1]'(by omega)).key, true⟩, ⟨(metas[3]'(by omega)).key, false⟩] [(metas[3]'(by omega)).key]) 0 +
        ABI.accDataLenOffset) = ((txAccSpecs c metas sg)[1]'(by omega)).dataLen ∧
      ((txAccSpecs c metas sg)[1]'(by omega)).dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
    refine ⟨UInt64.toNat_inj.mp (hLenA.trans hSz1), UInt64.le_iff_toNat_le.mpr ?_⟩
    rw [← hSz1, show (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = Market.size.toNat from hSzM]
    decide
  obtain ⟨hK1, hAF, hOwnPost⟩ := orc_commit bounds hLen hNd hClean hHi wire.above wire.infosEnd
    ((show (call.inv v).callerSlotPrivileges = v.callerSlotPrivileges from rfl).trans hVP) hNe13 hRes hInfosEq
    hWr0 hWr1 hSpecsEq hAgB hMem2 hEndMem hLens hPost
  have hNe01 : (metas[0]'(by omega)).key ≠ (metas[1]'(by omega)).key :=
    txAccSpecs_nonDup_key_ne c metas sg (by omega) (by omega) (by decide) (hNd 0) (hNd 1)
  have hRO (k : Pubkey) (hk : k ≠ (metas[1]'(by omega)).key) :
      (commitTx c [⟨(metas[1]'(by omega)).key, true⟩, ⟨(metas[3]'(by omega)).key, false⟩]
        [(metas[3]'(by omega)).key] t2).accts k = c.accts k :=
    commitTx_readOnly_eq c _ _ t2 (by
      unfold metaIsWritable
      simp [Ne.symm hk])
  refine ⟨hLen, w', ?_, hStep, hAF, fun a ha => (acctOrEmpty_eq_of_lookup ha) ▸ hOwn0,
    fun a ha => (hOwnPost a ha).trans hOwn0, fun a ha => (acctOrEmpty_eq_of_lookup ha) ▸ hOwnM,
    fun a ha => hOwnM' a (hK1.symm.trans ha)⟩
  refine absRel_except_foreign (k0 := (metas[0]'(by omega)).key) hR2 rfl hNeCore hNeSpl
    ⟨fun a ha => ?_, fun a ha => (hOwnPost a ha).trans hOwn0⟩ fun k hk0 => ?_
  · exact (acctOrEmpty_eq_of_lookup ((hRO _ hNe01).symm.trans ha)) ▸ hOwn0
  · by_cases hk1 : k = (metas[1]'(by omega)).key
    · subst hk1
      exact ⟨fun x hx => ⟨x, hK1.trans hx, rfl, rfl⟩, fun hN x' hx' =>
        nomatch hN.symm.trans (hK1.symm.trans hx')⟩
    · have hND : ¬ (k = (metas[0]'(by omega)).key ∨ k = (metas[1]'(by omega)).key) := fun h =>
        h.elim hk0 hk1
      exact ⟨fun x hx =>
        let ⟨x', hx', ho, hd, _⟩ := hAF.present k x hND ((hRO k hk1).symm.trans hx)
        ⟨x', hx', ho, hd⟩, fun hN x' hx' => (hAF.absent k hND ((hRO k hk1).symm.trans hN) x' hx').2⟩

/-- **Linked oracle crank refines Core `UpdateOracle`.** A successful compiled `OracleAdapter.handleCrank`
    run under the clock-carrying linked Core handler commits to a chain state related to an abstract world
    reached from `w` by the exact abstract `UpdateOracle` step. -/
theorem oracle_crank_linked_core_refines {coreId adpId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hR : AbsRel coreId c w) (bounds : AgaveTxBounds c metas sg ix)
    (hNeCore : adpId ≠ coreId) (hNeSpl : adpId ≠ splTokenProgId)
    (hCore4 : metaKeyOrZero metas 4 = coreId)
    (hRun : handleCrank ACC_MEM_LO
      (serializeLinkedCoreTx coreId c metas sg ix adpId (linkedCoreClock coreId c)) = .ok () post) :
    ∃ w', AbsRel coreId (commitTx c metas sg post) w' ∧ AbstractAdminStep w w' :=
  let ⟨_, w', hR', hStep, _⟩ := oracle_crank_linked_full hR bounds hNeCore hNeSpl hCore4 hRun
  ⟨w', hR', hStep⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOracleLinked."
end Percolator.Verify.AbstractOracleLinked
