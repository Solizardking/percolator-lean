import Percolator.Verify.AbstractOracleLinked
import Percolator.Verify.AbstractCoreShareFrame
import LeanSVM.Verify.Hygiene

/-!
Share side of compiled `OracleAdapter` Op 1 on a linked Core transaction (Issue #176).

`oracle_crank_linked_shares`: the companion share projection is unchanged by a linked oracle crank. The run
writes only the adapter (account 0, owned by the adapter program before and after) and the market (account 1,
owned by Core before and after), and every other account keeps its owner and data. The adapter program is
assumed not to be a tracked share program (`adpId ∉ track`), and Core is not tracked (`CoreSep`).
-/
namespace Percolator.Verify.AbstractOracleLinkedShares

open LeanSVM LeanSVM.Verify Percolator OracleAdapter
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractLinkedCoreClock Percolator.Verify.AbstractCompShares
open Percolator.Verify.AbstractCoreShareFrame Percolator.Verify.AbstractOracleLinked

/-- **Linked oracle crank keeps the share projection.** -/
theorem oracle_crank_linked_shares {coreId adpId : Pubkey} {track : List Pubkey} {c : AccountDb}
    {w : AbstractWorld} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hR : AbsRel coreId c w) (bounds : AgaveTxBounds c metas sg ix)
    (hNeCore : adpId ≠ coreId) (hNeSpl : adpId ≠ splTokenProgId)
    (hCore4 : metaKeyOrZero metas 4 = coreId) (hSep : CoreSep coreId track) (hAdp : adpId ∉ track)
    (hRun : handleCrank ACC_MEM_LO
      (serializeLinkedCoreTx coreId c metas sg ix adpId (linkedCoreClock coreId c)) = .ok () post) :
    sharesOf track (commitTx c metas sg post) = sharesOf track c := by
  obtain ⟨hLen, w', _, _, hAF, hA0, hA0', hM1, hM1'⟩ :=
    oracle_crank_linked_full hR bounds hNeCore hNeSpl hCore4 hRun
  refine sharesOf_eq_of_accountFrame hAF (fun k hk => ?_) (fun k hk => ?_)
  · rcases hk with rfl | rfl
    · exact sharesOf_none_of_owner fun a ha => (hA0 a ha) ▸ hAdp
    · exact sharesOf_none_of_owner fun a ha => (hM1 a ha) ▸ hSep.1
  · rcases hk with rfl | rfl
    · exact sharesOf_none_of_owner fun a ha => (hA0' a ha) ▸ hAdp
    · exact sharesOf_none_of_owner fun a ha => (hM1' a ha) ▸ hSep.1

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOracleLinkedShares."
end Percolator.Verify.AbstractOracleLinkedShares
