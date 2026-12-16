import Percolator.Verify.AbstractCoreRelWireLaw
import LeanSVM.Verify.Hygiene

/-!
# `AbstractCoreRelWire`: the seven vault ops preserve any lawful sum
-/

namespace Percolator.Verify.AbstractCoreRelWireVault

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open Classical AbstractSimpleSpecs AbstractVaultSpecs AgaveAuto TxCommitFrame TypedSimpleWire
open TypedChainSums.Transport (key_ne_dex)
open Core.SimpleOps Percolator.TypedAccounts PeelFrameAuto WireAuto.CpiBufAuto SymExec SvmPeel FrameAuto
open AbstractCoreRelWireBase AbstractCoreRelWireVaultFrame AbstractCoreRelWireCommit AbstractCoreRelWireLaw

variable {L : Meas} {w : TypedWorld} {c post : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}

/-- All seven vault handlers preserve the tracked DEX market-credit sum. -/
theorem vault_preserves (law : SumLaw L) {o : LiveOp}
    (scope : o ∈ [.depositCollateral, .withdrawCollateral, .depositInsurance, .withdrawInsurance,
      .claimReward, .depositBuffer, .withdrawBuffer])
    (inv : w.Inv c) (h : Sums L w.progId c w.dexKey) (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    Sums L w.progId (commitTx c metas signers sPost) w.dexKey := by
  cases o
  all_goals simp at scope
  case' depositCollateral =>
    obtain ⟨b, _, _, _, _, pre, out, _, _⟩ := handleDepositCollateral_complete_noWrap bounds policy w.hProgNe2022 run
    have out := out.1
  case' withdrawCollateral =>
    obtain ⟨b, _, _, _, _, _, pre, out, _, _, _⟩ := handleWithdrawCollateral_complete bounds policy w.hProgNe2022 run
    have out := out.1
  case' depositCollateral | withdrawCollateral =>
    apply preserve h
    · intro k
      by_cases eq : k = b.key 1
      · subst k
        obtain ⟨a, ha, _, hs, _⟩ := out.stateCommit
        exact sized pre.stPresent ha pre.stSize (hs.trans pre.stSize) (by decide)
      · exact vault_frame h22 pre out k eq
    · exact vault_capital inv pre out (by decide) (fun _ => law.capital _ _ _)
  case' depositInsurance =>
    obtain ⟨b, auth, _, link, _, _, pre, out, _⟩ := handleDepositInsurance_gen_noWrap bounds policy w.hProgNe2022 run
  case' depositBuffer =>
    obtain ⟨b, auth, _, link, _, _, pre, out⟩ := handleDepositBuffer_gen bounds policy w.hProgNe2022 run
  case' withdrawInsurance =>
    obtain ⟨b, _, link, _, _, _, enough, _, vaultEnough, pre, out⟩ :=
      handleWithdrawInsurance_gen bounds policy w.hProgNe2022 run
  case' withdrawBuffer =>
    obtain ⟨b, _, link, _, _, _, enough, _, vaultEnough, pre, out⟩ :=
      handleWithdrawBuffer_gen bounds policy w.hProgNe2022 run
  case' claimReward =>
    obtain ⟨b, _, link, _, _, _, enough, _, vaultEnough, pre, out, _⟩ :=
      handleClaimReward_complete bounds policy w.hProgNe2022 run
  all_goals
    have link' : (mktOf (b.acct 1)).dex = b.key 0 := (congrArg Market.dex pre.stRead).trans link
    apply vault_market h22 inv h pre out link' (fun _ => ⟨rfl, rfl⟩)
    intro eq
    obtain ⟨d, v, hd, _, vault, conserved, hv, hvI, _, _, _, backed, _⟩ := inv
    have rd : b.acct 0 = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← eq, hd]
    have oldCon : Conserves (dexOf (b.acct 0)) := rd ▸ conserved
    obtain ⟨da, _, _, _, dr⟩ := out.dexCommit
    obtain ⟨da', ha', hc⟩ := out.conservationCommit oldCon
    have ha : da' = da := Option.some.inj (ha'.symm.trans (by assumption))
    rw [ha, dr] at hc
    have creditBound := Sums.market_le h
      (show MarketAt w.progId w.dexKey c (b.key 1) (b.acct 1) from
        ⟨pre.stPresent, ⟨pre.stOwner, pre.stSize, pre.stMagic⟩, link'.trans eq.symm⟩)
    have read : c.acctOrEmpty w.dexKey = b.acct 0 := by
      simp only [eq, Chain.acctOrEmpty, pre.dexPresent]
    rw [read] at creditBound
  case' depositInsurance | depositBuffer =>
    have vk : b.key 5 = w.vaultKey := auth.vault.trans
      ((congrArg Dex.vaultPda pre.dexRead.symm).trans (rd ▸ vault))
    have rv : b.acct 5 = v := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, vk, hv]
    have hTok1 : b.key 6 = splTokenProgId :=
      (auth.vaultOwner.symm.trans (congrArg (·.owner) rv)).trans hvI.1
    obtain ⟨_, _, _, _, _, _, _, _, tokenBound, _⟩ := (out.spl hTok1).dstCommit
    rw [rv] at tokenBound
    have vb : (dexOf (b.acct 0)).vaultBalance.toNat + (byteArrayReadU64 ix 1).toNat < 2 ^ 64 := by
      rw [rd]
      omega
    dsimp only [dexOf] at vb
  case' withdrawInsurance | withdrawBuffer | claimReward =>
    replace enough := UInt64.le_iff_toNat_le.mp enough
    have mr : Market.read b.sPre (b.dataPtr 1) = mktOf (b.acct 1) := pre.stRead.symm
    rw [mr] at enough
    try rw [mr] at vaultEnough hc ⊢
    dsimp only [mktOf, dexOf] at enough vaultEnough
  case depositInsurance => exact law.depIns _ _ _ oldCon creditBound vb hc.2.2
  case depositBuffer => exact law.depBuf _ _ _ oldCon creditBound vb hc.2.2
  case withdrawInsurance => exact law.wdIns _ _ _ oldCon creditBound enough vaultEnough hc.2.2
  case withdrawBuffer => exact law.wdBuf _ _ _ oldCon creditBound enough vaultEnough hc.2.2
  case claimReward => exact law.reward _ _ _ oldCon creditBound enough vaultEnough hc.2.2

end Percolator.Verify.AbstractCoreRelWireVault

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreRelWireVault."
