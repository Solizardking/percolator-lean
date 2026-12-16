import Percolator.Verify.AbstractCoreRelWireT2FeeCore
import LeanSVM.Verify.Hygiene

/-!
# `AbstractCoreRelWire`: the liquidation fee stage for any lawful sum

The liquidation fee block pays the liquidator through a signed SPL transfer. `fee_credit` shows
it moves neither side of a lawful measure (the DEX only loses collateral-side fields, law field
`capital`) and packages what the commit needs to know about the two token slots as
`FeeAccounting`. `commit_frames` turns that into the account frame of the final `commitTx`.
-/

namespace Percolator.Verify.AbstractCoreRelWireT2Fee

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open TypedChainComposition TypedChainSums AbstractTradeWire1 AbstractTradeWire2 TypedLiqPhases AbstractKernelInvPfl
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs AbstractLiqMode1Base TypedLiqId TypedLiqEnv4
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.AgaveAuto
open TypedChainSums.Transport hiding KeyPres CreditFrame preserve nonlive_key sized framed pair credit_lookup
  avoid_frame
open AbstractCoreRelWireBase AbstractCoreRelWireLaw AbstractCoreRelWireT1

variable {L : Meas}
/-- A kept token slot key carries no market value before or after. -/
theorem keyPres_of_tokKeep {p d k : Pubkey} {c post : AccountDb} (h : TokKeep p c post k) :
    KeyPres L p d c post k := by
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

structure FeeAccounting (L : Meas) {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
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
      KeyPres L w.progId w.dexKey c (commitTx c metas signers post) (metas[j]'hj).key

theorem FeeFoot.accounting {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {t : SvmState} {ds : List Nat} (f : FeeFoot b hCpi t ds) :
    FeeAccounting L b hCpi t ds :=
  ⟨f.slots, f.dexNe, f.foot, fun tail slots j hj hit => keyPres_of_tokKeep (f.tokens tail slots j hj hit)⟩

theorem fee_credit (law : SumLaw L) {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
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
      sFeeIn = .ok () sFee) : Delta L sFeeIn sFee (b.dataPtr 0) (b.dataPtr 1) ∧
      ∃ ds, FeeAccounting L b hCpi sFee ds := by
  have ⟨delta, ds, foot⟩ := fee_foot accounts pf hnd hInv hPol h22 hi room cert capital lockedMm hMP hLe hVM run
  exact ⟨delta.1 L law, ds, foot.accounting⟩

theorem commit_frames {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {u t : SvmState} {ds ex : List Nat}
    (_hnd : ∀ i, b.nonDup i = true) (fee : FeeAccounting L b hCpi u ds)
    (tail : MemStackOr u t (DirtyData b ([0, 1, 2] ++ ex))) (_ex7 : ∀ j ∈ ex, j = 7) :
    (∀ j (hj : j < metas.length), NdSlot c metas signers j hj → j < 3 ∨ j = 7 →
      AccMemUnchanged b.sPre t (b.slotPtr j) 88) ∧
    CreditFrame c (commitTx c metas signers t)
      (fun k => ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ex ++ ds ∧ (metas[j]'hj).key = k) := by
  constructor
  · intro j hj ndj small
    have feeHdr : AccMemUnchanged b.sPre u (b.slotPtr j) 88 := fun _ hx =>
      (mem_clean fee.foot hj ndj (fun hit => by
        rcases fee.slots j hit with h | h
        all_goals omega) (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
    exact feeHdr.trans fun _ hx =>
      (mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl) hj ndj nofun
        (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
  · have avoid : SlotsAvoid c metas signers
        (fun k => ∃ j, ∃ hj : j < metas.length,
          j ∈ [0, 1, 2] ++ ex ++ ds ∧ (metas[j]'hj).key = k)
        (fun x => (DirtyData b ([0, 1, 2] ++ ex) x ∨ b.inDirtySlots ds x) ∨
          x.toNat < ACC_MEM_LO.toNat) := by
      intro j hj ndj clean x hx
      exact slot_avoid b hj ndj
        (fun hit => clean ⟨j, hj, List.mem_append_right _ hit, rfl⟩)
        (inSlotHeaderOrData_sub_inSlotFull
          (serializeTx_slot_info c metas signers ix w.progId b.hB hj ndj).2.1 hx)
        (Or.inl fun hit => clean ⟨j, hj, List.mem_append_left _ hit, rfl⟩)
    have frame := accountFrame_of_avoid (pid := w.progId) (s := b.sPreCpi hCpi) b.hB rfl
      ((fee.foot.trans tail).weaken fun _ hit => hit.elim
        (Or.imp_left (Or.imp_left fun ⟨j, hj, mem, ndj, span⟩ =>
          ⟨j, hj, List.mem_append_left _ mem, ndj, span⟩)) (Or.inl ∘ Or.inl)) avoid
    exact ⟨fun k a clean ha => by
      obtain ⟨a', ha', owner, bytes, _⟩ := frame.present k a clean ha
      exact ⟨a', ha', owner, bytes⟩, frame.absent⟩

end Percolator.Verify.AbstractCoreRelWireT2Fee

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreRelWireT2Fee."
