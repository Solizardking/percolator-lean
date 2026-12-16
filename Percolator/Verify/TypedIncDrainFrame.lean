import Percolator.Verify.TypedIncSafetyDefs

/-! # Incentives Struct Readback & `drainClosedAccount` Slot-Body Frame Helpers -/

namespace Percolator.Verify.TypedIncDrainFrame

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.AbstractGovOpTailA
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedIncSafetyDefs

theorem incCfg_read_from_slot {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {k : Pubkey} {sPost : SvmState} (exec : Bool)
    (hLen : sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = 208) :
    IncentiveConfig.readBytes (readChainAcctFromSlot sPost k (slotOf c metas sg j) exec).data =
      IncentiveConfig.read sPost (AccountView.dataPtr (slotOf c metas sg j)) := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hLo : ACC_MEM_LO.toNat ≤ (slotOf c metas sg j).toNat := hInfo.1
  have hHi : (slotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo.2.1
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPD := dataPtr_toNat_of_lt (a := slotOf c metas sg j) (by omega)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  let codec : TypedStructCodec IncentiveConfig := svm_codec IncentiveConfig
  have hCsz : codec.size.toNat = 208 := rfl
  have hSp : SpanValid (AccountView.dataPtr (slotOf c metas sg j)) IncentiveConfig.size := by
    have : IncentiveConfig.size.toNat = 208 := rfl
    exact ⟨by omega, by omega⟩
  exact codec.readBytes_eq hSp fun idx hidx =>
    readChainAcctFromSlot_byte sPost k (slotOf c metas sg j) exec idx (by
      rw [hLen]
      have : (208 : UInt64).toNat = 208 := rfl
      omega)

theorem incCfg_pre_read_from_slot {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = 208) :
    IncentiveConfig.read (serializeTx c metas sg ix pid) (AccountView.dataPtr (slotOf c metas sg j)) =
      incCfgRecord c (metas[j]'hj).key := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hLo : ACC_MEM_LO.toNat ≤ (slotOf c metas sg j).toNat := hInfo.1
  have hHi : (slotOf c metas sg j).toNat + 88 + 208 + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    hSz ▸ hInfo.2.1
  have hPD := dataPtr_toNat_of_lt (a := slotOf c metas sg j) (by omega)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  let codec : TypedStructCodec IncentiveConfig := svm_codec IncentiveConfig
  have hCsz : codec.size.toNat = 208 := rfl
  have hSp : SpanValid (AccountView.dataPtr (slotOf c metas sg j)) IncentiveConfig.size := by
    have : IncentiveConfig.size.toNat = 208 := rfl
    exact ⟨by omega, by omega⟩
  exact (codec.readBytes_eq (ba := (c.acctOrEmpty (metas[j]'hj).key).data) hSp
    fun idx hidx => (hInfo.2.2.2.2.2.2.2.2.2 idx (by omega)).symm).symm

theorem incPool_read_from_slot {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {k : Pubkey} {sPost : SvmState} (exec : Bool)
    (hLen : sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) = 104) :
    EpochPool.readBytes (readChainAcctFromSlot sPost k (slotOf c metas sg j) exec).data =
      EpochPool.read sPost (AccountView.dataPtr (slotOf c metas sg j)) := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hLo : ACC_MEM_LO.toNat ≤ (slotOf c metas sg j).toNat := hInfo.1
  have hHi : (slotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo.2.1
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPD := dataPtr_toNat_of_lt (a := slotOf c metas sg j) (by omega)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  let codec : TypedStructCodec EpochPool := svm_codec EpochPool
  have hCsz : codec.size.toNat = 104 := rfl
  have hSp : SpanValid (AccountView.dataPtr (slotOf c metas sg j)) EpochPool.size := by
    have : EpochPool.size.toNat = 104 := rfl
    exact ⟨by omega, by omega⟩
  exact codec.readBytes_eq hSp fun idx hidx =>
    readChainAcctFromSlot_byte sPost k (slotOf c metas sg j) exec idx (by
      rw [hLen]
      have : (104 : UInt64).toNat = 104 := rfl
      omega)

theorem incPool_pre_read_from_slot {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = 104) :
    EpochPool.read (serializeTx c metas sg ix pid) (AccountView.dataPtr (slotOf c metas sg j)) =
      incPoolRecord c (metas[j]'hj).key := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hLo : ACC_MEM_LO.toNat ≤ (slotOf c metas sg j).toNat := hInfo.1
  have hHi : (slotOf c metas sg j).toNat + 88 + 104 + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    hSz ▸ hInfo.2.1
  have hPD := dataPtr_toNat_of_lt (a := slotOf c metas sg j) (by omega)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  let codec : TypedStructCodec EpochPool := svm_codec EpochPool
  have hCsz : codec.size.toNat = 104 := rfl
  have hSp : SpanValid (AccountView.dataPtr (slotOf c metas sg j)) EpochPool.size := by
    have : EpochPool.size.toNat = 104 := rfl
    exact ⟨by omega, by omega⟩
  exact (codec.readBytes_eq (ba := (c.acctOrEmpty (metas[j]'hj).key).data) hSp
    fun idx hidx => (hInfo.2.2.2.2.2.2.2.2.2 idx (by omega)).symm).symm

theorem incChk_pre_read_from_slot {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = 160) :
    ReceiptCheckpoint.read (serializeTx c metas sg ix pid) (AccountView.dataPtr (slotOf c metas sg j)) =
      incChkRecord c (metas[j]'hj).key := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hLo : ACC_MEM_LO.toNat ≤ (slotOf c metas sg j).toNat := hInfo.1
  have hHi : (slotOf c metas sg j).toNat + 88 + 160 + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    hSz ▸ hInfo.2.1
  have hPD := dataPtr_toNat_of_lt (a := slotOf c metas sg j) (by omega)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  let codec : TypedStructCodec ReceiptCheckpoint := svm_codec ReceiptCheckpoint
  have hCsz : codec.size.toNat = 160 := rfl
  have hSp : SpanValid (AccountView.dataPtr (slotOf c metas sg j)) ReceiptCheckpoint.size := by
    have : ReceiptCheckpoint.size.toNat = 160 := rfl
    exact ⟨by omega, by omega⟩
  exact (codec.readBytes_eq (ba := (c.acctOrEmpty (metas[j]'hj).key).data) hSp
    fun idx hidx => (hInfo.2.2.2.2.2.2.2.2.2 idx (by omega)).symm).symm

theorem incDrainClosed_to_gov {acc dest : AccountView} {sPre sPost : SvmState}
    (hOk : IncentivesModule.drainClosedAccount acc dest sPre = .ok () sPost) :
    GovernanceModule.drainClosedAccount acc dest sPre = .ok () sPost := by
  unfold IncentivesModule.drainClosedAccount AccountView.requireNonDup at hOk
  unfold GovernanceModule.drainClosedAccount AccountView.requireNonDup
  simp only [bind_assoc] at hOk ⊢
  rcases (bind_ok_iff ..).mp hOk with ⟨v1, s1, h1, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s2, h2, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨v3, s3, h3, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s4, h4, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨v5, s5, h5, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s6, h6, hRest⟩
  obtain ⟨hc2, hs2⟩ := (require_ok_iff ..).mp h2
  obtain ⟨hc6, hs6⟩ := (require_ok_iff ..).mp h6
  rw [(bind_ok_iff ..).mpr ⟨v1, s1, h1, (bind_ok_iff ..).mpr ⟨(), s2,
      (require_ok_iff ..).mpr ⟨hc2, hs2⟩, (bind_ok_iff ..).mpr ⟨v3, s3, h3,
      (bind_ok_iff ..).mpr ⟨(), s4, h4, (bind_ok_iff ..).mpr ⟨v5, s5, h5,
      (bind_ok_iff ..).mpr ⟨(), s6, (require_ok_iff ..).mpr ⟨hc6, hs6⟩, hRest⟩⟩⟩⟩⟩⟩]

theorem incDrainClosed_nonDup_dest {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPre sPost : SvmState} (hB : AgaveTxBounds c metas sg ix)
    {a d : Nat} (hd : d < metas.length)
    (hDmk : sPre.mem (slotOf c metas sg d) = (serializeTx c metas sg ix pid).mem (slotOf c metas sg d))
    (hDr : IncentivesModule.drainClosedAccount (slotOf c metas sg a) (slotOf c metas sg d) sPre = .ok () sPost) :
    ((txAccSpecs c metas sg)[d]'((txAccSpecs_length c metas sg).symm ▸ hd)).isDup = false :=
  drainClosed_nonDup_dest hB hd hDmk (incDrainClosed_to_gov hDr)

theorem incDrainClosed_preserves_slotBody {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPre sPost : SvmState} (hB : AgaveTxBounds c metas sg ix)
    {a d j : Nat} (ha : a < metas.length) (hd : d < metas.length) (hj : j < metas.length)
    (hnda : ((txAccSpecs c metas sg)[a]'((txAccSpecs_length c metas sg).symm ▸ ha)).isDup = false)
    (hndd : ((txAccSpecs c metas sg)[d]'((txAccSpecs_length c metas sg).symm ▸ hd)).isDup = false)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hNe : a ≠ j) (hSpHi : sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDr : IncentivesModule.drainClosedAccount (slotOf c metas sg a) (slotOf c metas sg d) sPre = .ok () sPost) :
    ∀ x, SlotBody (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
      sPost.mem x = sPre.mem x :=
  drainClosed_preserves_slotBody (pid := pid) hB ha hd hj hnda hndd hndj hNe hSpHi (incDrainClosed_to_gov hDr)

theorem incDrainClosed_self_dead {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPre sPost : SvmState} (hB : AgaveTxBounds c metas sg ix)
    {a d : Nat} (ha : a < metas.length) (hd : d < metas.length)
    (hnda : ((txAccSpecs c metas sg)[a]'((txAccSpecs_length c metas sg).symm ▸ ha)).isDup = false)
    (hSpHi : sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDmk : sPre.mem (slotOf c metas sg d) = (serializeTx c metas sg ix pid).mem (slotOf c metas sg d))
    (hDr : IncentivesModule.drainClosedAccount (slotOf c metas sg a) (slotOf c metas sg d) sPre = .ok () sPost) :
    sPost.readU64 (slotOf c metas sg a + ABI.accDataLenOffset) =
      sPre.readU64 (slotOf c metas sg a + ABI.accDataLenOffset) ∧
    sPost.readU32 (AccountView.dataPtr (slotOf c metas sg a)) = IncentivesModule.DEAD_MAGIC :=
  drainClosed_self_dead hB ha hd hnda hSpHi hDmk (incDrainClosed_to_gov hDr)

theorem dataSpan_disj_slotBody {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hNe : i ≠ j)
    (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {sz : UInt64} (hSzI : (c.acctOrEmpty (metas[i]'hi).key).data.size = sz.toNat)
    {x : Ptr} (hx : SlotBody (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x) :
    ¬ inSpan (AccountView.dataPtr (slotOf c metas sg i)) sz x := by
  intro hIn
  have hInfoI := serializeTx_slot_info c metas sg ix pid hB hi hndi
  have hHiI : (slotOf c metas sg i).toNat + 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoI.2.1
  have hPDi := dataPtr_toNat_of_lt (a := slotOf c metas sg i) (by omega)
  unfold inSpan at hIn
  have hFullI : inSlotFull (slotOf c metas sg i) (c.acctOrEmpty (metas[i]'hi).key).data.size x :=
    ⟨by omega, by omega⟩
  exact inSlotFull_disjoint_of_ne c metas sg ix pid hB hi hj hNe hndi hndj
    (slotBody_sub_inSlotFull hx) hFullI

theorem dataSpan_disj_slotHdr {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length)
    (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {sz : UInt64} (hSzI : (c.acctOrEmpty (metas[i]'hi).key).data.size = sz.toNat)
    {x : Ptr} (hx1 : (slotOf c metas sg j).toNat ≤ x.toNat)
    (hx2 : x.toNat < (slotOf c metas sg j).toNat + 88) :
    ¬ inSpan (AccountView.dataPtr (slotOf c metas sg i)) sz x := by
  intro hIn
  have hInfoI := serializeTx_slot_info c metas sg ix pid hB hi hndi
  have hHiI : (slotOf c metas sg i).toNat + 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoI.2.1
  have hPDi := dataPtr_toNat_of_lt (a := slotOf c metas sg i) (by omega)
  unfold inSpan at hIn
  by_cases hij : i = j
  · subst hij
    omega
  · have hFullI : inSlotFull (slotOf c metas sg i) (c.acctOrEmpty (metas[i]'hi).key).data.size x :=
      ⟨by omega, by omega⟩
    have hFullJ : inSlotFull (slotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x :=
      ⟨hx1, by omega⟩
    exact inSlotFull_disjoint_of_ne c metas sg ix pid hB hi hj hij hndi hndj hFullJ hFullI

theorem slot_owner_len_of_writesOnly {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState} {written : List (Ptr × UInt64)}
    (hB : AgaveTxBounds c metas sg ix) {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hWO : AbstractGovernanceSpecs.WritesOnly (serializeTx c metas sg ix pid) sPost written)
    (hOut : ∀ x, (slotOf c metas sg j).toNat ≤ x.toNat → x.toNat < (slotOf c metas sg j).toNat + 88 →
      ∀ w ∈ written, ¬ inSpan w.1 w.2 x) :
    readPubkey sPost (AccountView.ownerPtr (slotOf c metas sg j)) = (c.acctOrEmpty (metas[j]'hj).key).owner ∧
    sPost.readU64 (slotOf c metas sg j + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hLo : ACC_MEM_LO.toNat ≤ (slotOf c metas sg j).toNat := hInfo.1
  have hHi : (slotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo.2.1
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hOwnNW : (AccountView.ownerPtr (slotOf c metas sg j)).toNat = (slotOf c metas sg j).toNat + 40 := by
    have : ABI.accOwnerOffset.toNat = 40 := rfl
    rw [AccountView.ownerPtr, u64_add_toNat_noWrap (by omega), this]
  have hLenNW : (slotOf c metas sg j + ABI.accDataLenOffset).toNat = (slotOf c metas sg j).toNat + 80 := by
    have : ABI.accDataLenOffset.toNat = 80 := rfl
    rw [u64_add_toNat_noWrap (by omega), this]
  have h8 : (8 : UInt64).toNat = 8 := rfl
  exact ⟨(AbstractIncMintCpiH.readPk_eq_of_mem_agree (by omega) fun x hx1 hx2 =>
      hWO x (by omega) (hOut x (by omega) (by omega))).trans hInfo.2.2.2.2.1,
    (readU64_eq_of_memEqRange (by omega) fun x hx =>
      hWO x (by
        unfold inSpan at hx
        omega) (hOut x (by
        unfold inSpan at hx
        omega) (by
        unfold inSpan at hx
        omega))).trans hInfo.2.2.2.2.2.2.1⟩

end Percolator.Verify.TypedIncDrainFrame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncDrainFrame."
