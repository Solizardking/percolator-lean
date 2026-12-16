import Percolator.Verify.AbstractCoreRelWireT2FeeCore
import LeanSVM.Verify.Hygiene
/-!
# `PortfolioSums` liquidation: the fee CPI stage (percolator-lean#78)
The `FeeAccounting` footprint of the liquidation fee transfer and the credit balance of the fee block
against `Dex.totalCapital`, both read off the measure-free `AbstractCoreRelWireT2Fee.fee_foot`.
-/
namespace Percolator.Verify.AbstractPortfolioSumsT2
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.MathSpecs Percolator
open LeanSVM.Math
open TypedChainComposition TypedChainSums AbstractTradeWire1 TypedLiqPhases
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs AbstractKernelInvPfl
open AbstractTradeWire2 AbstractLiqMode1Base TypedLiqId TypedLiqEnv4
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.AgaveAuto
open TypedChainSums.Transport
open AbstractCoreRelWireT2Fee (TokKeep FeeFoot fee_foot)
/-- A kept token slot key carries no portfolio credit before or after. -/
theorem keyPres_of_tokKeep {p d k : Pubkey} {c post : AccountDb} (h : TokKeep p c post k) :
    KeyPres p d c post k := by
  rcases h with ⟨a, b, ha, hb, sa, sb⟩ | ⟨hP, hQ⟩ | ⟨hK1, hK2⟩
  · exact sized ha hb sa sb (by decide)
  · exact nonlive_key (fun a ha hm => hP a ha hm.1) (fun a ha hm => hQ a ha hm.1)
  · exact framed (D := fun x => x ≠ k)
      ⟨fun _ a hn ha => by
        simp only [ne_eq, Decidable.not_not] at hn
        subst hn
        exact hK1 a ha,
        fun _ hn hNone a' ha' => by
          simp only [ne_eq, Decidable.not_not] at hn
          subst hn
          exact hK2 hNone a' ha'⟩ (by simp)
structure FeeAccounting {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {w : TypedWorld} (b : TxSlotBundle c metas signers ix w.progId 7)
    (hCpi : VerifyCpiHandler) (t : SvmState) (ds : List Nat) : Prop where
  slots : ∀ j, j ∈ ds → j = 3 ∨ j = 5
  dexNe : b.key 0 ≠ w.dexKey → ∀ {post : SvmState} {ex : List Nat},
    MemStackOr t post (DirtyData b ex) → (∀ j ∈ ex, j < 3 ∨ j = 7) →
    (∀ j (hj : j < metas.length), j ∈ ds → (metas[j]'hj).key ≠ w.dexKey) ∨
    (∀ dA : ChainAcct, c.accts w.dexKey = some dA →
      ∃ d', (commitTx c metas signers post).accts w.dexKey = some d' ∧ d'.data = dA.data)
  foot : MemStackOr (b.sPreCpi hCpi) t (fun x =>
    (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots ds x) ∨ x.toNat < ACC_MEM_LO.toNat)
  tokens : ∀ {post : SvmState} {ex : List Nat}, MemStackOr t post (DirtyData b ex) →
    (∀ j ∈ ex, j < 3 ∨ j = 7) → ∀ j (hj : j < metas.length), j ∈ ds →
      KeyPres w.progId w.dexKey c (commitTx c metas signers post) (metas[j]'hj).key
theorem fee_credit {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sFeeIn sFee : SvmState} {cap lock liqFee slotIdx : UInt64}
    (accounts : DMPCtx c metas signers ix w.progId)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true) (hInv : w.Inv c) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hi : slotIdx.toNat < 8) (room : StackRoom sFeeIn 904)
    (cert : TxCert (b.sPreCpi hCpi) sFeeIn (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (capital : (PortfolioHeader.read sFeeIn (b.dataPtr 2)).capital = cap)
    (lockedMm : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm = lock)
    (hMP : TypedLiqMeta.MPq (b.sPreCpi hCpi) sFeeIn) (hLe : liqFee.toNat ≤ cap.toNat + lock.toNat)
    (hVM : checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi))
    (run : liqFeeBlock (b.dataPtr 0) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) slotIdx) cap lock liqFee
      (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (AccountView.keyPtr (b.slotPtr 0))
      sFeeIn = .ok () sFee) : CreditDelta (b.dataPtr 0) (b.dataPtr 2) sFeeIn sFee ∧
      ∃ ds, FeeAccounting b hCpi sFee ds := by
  have ⟨delta, ds, foot⟩ := fee_foot accounts pf hnd hInv hPol h22 hi room cert capital lockedMm hMP hLe hVM run
  exact ⟨delta.2, ds, foot.slots, foot.dexNe, foot.foot,
    fun tail slots j hj hit => keyPres_of_tokKeep (foot.tokens tail slots j hj hit)⟩
end Percolator.Verify.AbstractPortfolioSumsT2
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractPortfolioSumsT2."
