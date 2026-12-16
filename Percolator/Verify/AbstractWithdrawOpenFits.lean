/-
  Percolator.Verify.AbstractWithdrawOpenFits -- Issues #110, #171:
  live MM / IM recomputation bounds and the Op 7 account-meta list with trailing markets.
-/
import Percolator.Verify.TypedMultiMarketOutageExit
import Percolator.Verify.AbstractLiqMultiExistsL
import Percolator.Verify.AbstractWindDownLosingLeg
import LeanSVM.Verify.ConstructiveChainAuto
import LeanSVM.Verify.MultiAccountFrameAuto
import LeanSVM.Verify.StructFrameAuto
import LeanSVM.Verify.DispatchFrameTactic

namespace Percolator.Verify.AbstractWithdrawOpenMultiLeg

open LeanSVM LeanSVM.Verify Percolator.TypedAccounts Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedOutageExit (withdrawMetas)

/-- The arithmetic bounds needed to recompute live MM and IM, including the ADL dust cushion. -/
def LiveMarginFits (L : Leg) (M : Market) : Prop :=
  (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
  marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
    adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
  marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat +
    adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64

/-- Op 7 account metas: the seven base accounts followed by one read-only trailing
    market account per open leg. -/
def withdrawMultiMetas (dexKey pflKey ownerKey destKey mintKey vaultKey tokKey : Pubkey)
    (trailKeys : List Pubkey) : List TxAccMeta :=
  withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey ++
    trailKeys.map fun k => ⟨k, false⟩

theorem withdrawMultiMetas_length (dexKey pflKey ownerKey destKey mintKey vaultKey tokKey : Pubkey)
    (trailKeys : List Pubkey) :
    (withdrawMultiMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey trailKeys).length =
      7 + trailKeys.length := by
  simp only [withdrawMultiMetas, withdrawMetas, List.length_append, List.length_map, List.length_cons,
    List.length_nil]

/-- Slot `7 + r` of the meta list is the read-only `r`-th trailing market. -/
theorem withdrawMultiMetas_trail {dexKey pflKey ownerKey destKey mintKey vaultKey tokKey : Pubkey}
    {trailKeys : List Pubkey} {r : Nat} (hr : r < trailKeys.length)
    (h : 7 + r < (withdrawMultiMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey trailKeys).length) :
    (withdrawMultiMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey trailKeys)[7 + r] =
      ⟨trailKeys[r], false⟩ := by
  simp only [withdrawMultiMetas, List.getElem_append_right (show (withdrawMetas dexKey pflKey ownerKey
    destKey mintKey vaultKey tokKey).length ≤ 7 + r from by simp [withdrawMetas])]
  simp [withdrawMetas, List.getElem_map]

end Percolator.Verify.AbstractWithdrawOpenMultiLeg

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWithdrawOpenMultiLeg."
