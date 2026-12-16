import Percolator.Verify.AbstractVaultSpecsCollateral
import LeanSVM.Verify.SplTransferAuto
import LeanSVM.Verify.WireAuto
import LeanSVM.Verify.AgaveAuto
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.AbstractTradeWire1
import Percolator.Verify.TypedLiqPhases
import Percolator.Verify.AbstractLiqMode1Base
import Percolator.Verify.TypedLiqId
import Percolator.Verify.TypedLiqMeta
import Percolator.Verify.TypedLiqEnv4
namespace Percolator.Verify.AbstractTradeWire2
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.Kernels.Specs.InvMkt
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractTradeWire1 Percolator.Verify.AbstractKernelInvPfl
open Percolator.Verify.TypedLiqPhases Percolator.Verify.AbstractLiqMode1Base Percolator.Verify.TypedLiqId
open Percolator.Verify.TypedLiqMeta (MPq)
open Percolator.Verify.TypedLiqEnv4
open Percolator.Verify.AbstractVaultSpecs (VaultTokenFields token_slot_present kernel_checkToken_iff)
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.AgaveAuto
open TypedVaultWire (DirtyOK)
/-- The canonical slot `i` of the transaction is not a duplicate. -/
abbrev NdSlot (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (i : Nat) (hi : i < metas.length) : Prop :=
  ((txAccSpecs c metas signers)[i]'(by rwa [txAccSpecs_length])).isDup = false
section Liquidation
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
abbrev DirtyData (b : TxSlotBundle c metas signers ix progId 7) (ds : List Nat) (x : Ptr) : Prop :=
  ∃ (j : Nat) (hj : j < metas.length), j ∈ ds ∧ NdSlot c metas signers j hj ∧
    inSpanNat (b.dataPtr j) ((c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat) x
theorem dirty_lift {b : TxSlotBundle c metas signers ix progId 7} {ds : List Nat} {x : Ptr}
    (h : b.inDirtyDataSlots ds x) : DirtyData b ds x := by
  obtain ⟨i, mem, nd, lo, hi⟩ := h
  exact ⟨i.val, Nat.lt_of_lt_of_le i.isLt b.hLen, mem, b.hNonDup i nd, lo, hi⟩
theorem span7_dirty {b : TxSlotBundle c metas signers ix progId 7}
    (b8 : TxSlotBundle c metas signers ix progId 8) (canon : b8.nonDup 7 = true)
    (hz7 : (c.acctOrEmpty (metas[7]'(Nat.lt_of_lt_of_le (by decide) b8.hLen)).key).data.size = PflOff.size.toNat)
    {x : Ptr} (hx : inSpan (AccountView.dataPtr (b8.slotPtr 7)) PflOff.size x) : DirtyData b [0, 1, 2, 7] x := by
  have h8 := b8.hLen
  have eqD : AccountView.dataPtr (b8.slotPtr 7) = b.dataPtr 7 := rfl
  rw [eqD] at hx
  exact ⟨7, by omega, by decide, b8.hNonDup 7 canon, hx.1,
    Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq hz7.symm) (Nat.le_add_right _ _)) _)⟩
theorem slot_avoid (b : TxSlotBundle c metas signers ix progId 7) {ds0 ds1 : List Nat} {j : Nat}
    (hj : j < metas.length) (ndj : NdSlot c metas signers j hj) (c1 : j ∉ ds1)
    {x : Ptr} (hxF : inSlotFull (b.slotPtr j) (c.acctOrEmpty (metas[j]'hj).key).data.size x)
    (hx0 : j ∉ ds0 ∨ x.toNat < (b.slotPtr j).toNat + 88) :
    ¬ ((DirtyData b ds0 x ∨ b.inDirtySlots ds1 x) ∨ x.toNat < ACC_MEM_LO.toNat) := by
  have info := serializeTx_slot_info c metas signers ix progId b.hB hj ndj
  have hsj : b.slotPtr j = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j := rfl
  rintro ((⟨i, hi, mi, ndi, hit⟩ | ⟨i, mi, ndi, hit⟩) | low)
  · have ihi : (b.slotPtr i).toNat + 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (serializeTx_slot_info c metas signers ix progId b.hB hi ndi).2.1
    have hd : (b.dataPtr i).toNat = (b.slotPtr i).toNat + 88 := dataPtr_toNat_of_lt (by omega)
    unfold inSpanNat at hit
    rw [hd] at hit
    by_cases eq : i = j
    · subst eq
      exact hx0.elim (· mi) fun h88 => by omega
    · exact inSlotFull_disjoint_of_ne c metas signers ix progId b.hB hi hj eq ndi ndj (hsj ▸ hxF)
        (show inSlotFull (b.slotPtr i) _ x from ⟨by omega, by omega⟩)
  · exact inSlotFull_disjoint_of_ne c metas signers ix progId b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen) hj
      (fun eq => c1 (eq ▸ mi)) (b.hNonDup i ndi) ndj (hsj ▸ hxF) hit
  · exact Nat.not_lt_of_ge (Nat.le_trans info.1 (hsj ▸ hxF).1) low
theorem mem_clean {b : TxSlotBundle c metas signers ix progId 7} {ds0 ds1 : List Nat} {s0 s1 : SvmState}
    (fr : MemStackOr s0 s1 (fun x => (DirtyData b ds0 x ∨ b.inDirtySlots ds1 x) ∨ x.toNat < ACC_MEM_LO.toNat))
    {j : Nat} (hj : j < metas.length) (ndj : NdSlot c metas signers j hj) (c1 : j ∉ ds1)
    {w : Nat} (nw : j ∉ ds0 ∨ w = 88) (fit : w ≤ 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size)
    {x : Ptr} (hx : inSpanNat (b.slotPtr j) w x) : s1.mem x = s0.mem x :=
  fr x fun h => h.elim (fun st => Nat.not_lt_of_ge (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
    (Nat.le_trans (serializeTx_slot_info c metas signers ix progId b.hB hj ndj).1 hx.1)) st)
    (slot_avoid b hj ndj c1 ⟨hx.1, Nat.lt_of_lt_of_le hx.2
      (Nat.add_le_add_left (Nat.le_trans fit (Nat.le_add_right _ _)) _)⟩
      (nw.elim Or.inl fun hw => Or.inr (hw ▸ hx.2)))
theorem liq_data_clear {b : TxSlotBundle c metas signers ix progId 7} {i : Fin 7} {ds : List Nat}
    (nd : b.nonDup i = true) (clean : i.val ∉ ds) {sz : UInt64} (fit : sz.toNat ≤ (b.acct i).data.size)
    (x : Ptr) (hx : inSpan (b.dataPtr i.val) sz x) : ¬ (b.inDirtySlots ds x ∨ x.toNat < ACC_MEM_LO.toNat) :=
  have r := FrameAuto.slot_data_span nd (Nat.le_add_right_of_le fit)
  fun h => slot_avoid b (ds0 := []) (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) clean
    ⟨Nat.le_trans r.1 hx.1, Nat.lt_of_lt_of_le hx.2 r.2⟩ (Or.inl nofun) (Or.imp_left Or.inr h)
theorem lt_3 {j : Nat} (h : j ∈ [0, 1, 2]) : j < 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega
theorem size_le {n : Nat} {b : TxSlotBundle c metas signers ix progId n} {i : Fin n} {a : ChainAcct} {N : Nat}
    (e : c.accts (b.key i) = some a) (z : a.data.size = N) : N ≤ (b.acct i).data.size :=
  Nat.le_of_eq (by rw [← z, show b.acct i = a from acctOrEmpty_eq_of_lookup e])
theorem liq_key_ne {w : TypedWorld} (hInv : w.Inv c) {k : Pubkey} {a : ChainAcct} (e : c.accts k = some a)
    {N : Nat} (z : a.data.size = N) : (N ≠ 165 → k ≠ w.vaultKey) ∧ (N ≠ 136 → k ≠ w.dexKey) := by
  obtain ⟨dA, vA, hdA, hDexA, -, -, hvA, hvI, -⟩ := id hInv
  refine ⟨fun hv => ?_, fun hd => ?_⟩
  all_goals rintro rfl
  · exact hv (z ▸ Option.some.inj (hvA.symm.trans e) ▸ hvI.2.1)
  · exact hd (z ▸ Option.some.inj (hdA.symm.trans e) ▸ hDexA.2.1)
theorem pfl_dirty {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId n} {i : Fin n}
    {t : SvmState} {a : ChainAcct} (old : c.accts (b.key i) = some a) (typed : IsPflAcct w.progId a)
    (rd : TxCommitFrame.SlotReadback b t i) (link : (PortfolioHeader.read t (b.dataPtr i.val)).dex = (pflOf a).dex)
    (sum : (pflOf a).dex = w.dexKey → GSum t (b.dataPtr i.val)) :
    DirtyOK w c (commitTx c metas signers t) (b.key i) := by
  have eq : b.acct i = a := acctOrEmpty_eq_of_lookup old
  obtain ⟨hdr, legs⟩ := rd.readArray portfolioLayout (eq ▸ Nat.le_of_eq typed.2.1.symm)
  exact .of_lookups old rd.lookup
    (fun hm => absurd (hm.2.1.symm.trans ((rd.data_size_eq.trans (congrArg (·.data.size) eq)).trans typed.2.1))
      (by decide))
    (fun _ key => TypedCommitAndSplBridge.pflMmExact_of_svmActiveLegSum hdr legs
      (sum ((congrArg PortfolioHeader.dex hdr).trans link ▸ key)))
    (fun hm => absurd (hm.2.1.symm.trans typed.2.1) (by decide))
    (fun hr => absurd (typed.2.2.symm.trans hr.2.2) (by decide))
def TrackPost (d m p : Ptr) (s t : SvmState) (fee : Nat) : Prop :=
  MktGlobalInv (Market.read t m) ∧ DexBucketsConserved (Dex.read t d) ∧ GSum t p ∧
    mktFrozenFields (Market.read t m) = mktFrozenFields (Market.read s m) ∧
    (Dex.read t d).quoteMint = (Dex.read s d).quoteMint ∧ (Dex.read t d).vaultPda = (Dex.read s d).vaultPda ∧
    (Dex.read t d).vaultBalance.toNat + fee = (Dex.read s d).vaultBalance.toNat
structure FeeStage (w : TypedWorld) (b : TxSlotBundle c metas signers ix w.progId 7)
    (hCpi : VerifyCpiHandler) (sFee : SvmState) (slotIdx : UInt64) (dsS : List Nat) (fee : Nat) : Prop where
  hdsS : ∀ j, j ∈ dsS → j = 3 ∨ j = 5
  dexNe : b.key 0 ≠ w.dexKey → ∀ {sPost : SvmState} {ds : List Nat},
    MemStackOr sFee sPost (DirtyData b ds) → (∀ j ∈ ds, j < 3 ∨ j = 7) →
    (∀ j (hj : j < metas.length), j ∈ dsS → (metas[j]'hj).key ≠ w.dexKey) ∨
    (∀ dA : ChainAcct, c.accts w.dexKey = some dA →
      ∃ d', (commitTx c metas signers sPost).accts w.dexKey = some d' ∧
        d'.owner = dA.owner ∧ d'.data = dA.data)
  splCommit : ∀ {sPost : SvmState} {ds : List Nat},
    MemStackOr sFee sPost (DirtyData b ds) → (∀ j ∈ ds, j < 3 ∨ j = 7) →
    (∀ j (hj : j < metas.length), j ∈ dsS → DirtyOK w c (commitTx c metas signers sPost) (metas[j]'hj).key) ∧
    (∀ vA : ChainAcct, c.accts w.vaultKey = some vA →
      ((∀ j (hj : j < metas.length), j ∈ dsS → (metas[j]'hj).key ≠ w.vaultKey) →
        ∃ a', (commitTx c metas signers sPost).accts w.vaultKey = some a' ∧
          a'.owner = vA.owner ∧ a'.data = vA.data) →
      vA.isInitSplTokenV1 → vA.splDelegateOpt = 0 →
      ∃ v', (commitTx c metas signers sPost).accts w.vaultKey = some v' ∧ v'.isInitSplTokenV1 ∧
        v'.splMint = vA.splMint ∧ v'.splOwner = vA.splOwner ∧ v'.splDelegateOpt = 0 ∧
        (if b.key 0 = w.dexKey then v'.splAmount.toNat + fee = vA.splAmount.toNat
         else vA.splAmount.toNat ≤ v'.splAmount.toNat))
  foot : MemStackOr (b.sPreCpi hCpi) sFee (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots dsS x) ∨
    x.toNat < ACC_MEM_LO.toNat)
  id : DMId (b.sPreCpi hCpi) sFee (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
  keeps : MktGlobalInv (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)) →
    DexBucketsConserved (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)) → GSum (b.sPreCpi hCpi) (b.dataPtr 2) →
    TrackPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.sPreCpi hCpi) sFee fee
  act : (Leg.read sFee (legPtrAt (b.dataPtr 2) slotIdx)).active ≠ 0
  room : StackRoom sFee 456
end Liquidation
end Percolator.Verify.AbstractTradeWire2
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeWire2."
