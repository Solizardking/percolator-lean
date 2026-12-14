import Percolator.Verify.TypedIncClaimCfgFrame
import Percolator.Verify.TypedIncentivesSpecs

/-!
# Shared Record Bridges and Disjointness Helpers for Op 2 (`SubmitReceipt`)

Bridges chain-level `EpochPool`/`ReceiptCheckpoint` reads with serialized `SvmState` reads,
and provides compact constructors for `isLivePoolFor`/`isLiveChkFor` and key-vs-data disjointness.
-/

namespace Percolator.Verify.TypedIncClaimOp2Bridge

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedGovernanceSpecs Percolator.Verify.TypedIncentivesSpecs
open Percolator.Verify.TypedIncClaimMath Percolator.Verify.TypedIncClaimLayout
open Percolator.Verify.TypedIncClaimFrame Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedIncClaimOp5Pres Percolator.Verify.TypedIncClaimOp4Aux
open Percolator.Verify.TypedIncClaimCfgFrame

theorem poolRecord_eq_read_slot {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hWr : metaIsWritable metas (metas[j]'hj).key = true)
    (hSz : ((commitTx c metas sg sPost).acctOrEmpty (metas[j]'hj).key).data.size = EpochPool.size.toNat) :
    poolRecord (commitTx c metas sg sPost) (metas[j]'hj).key =
      EpochPool.read sPost (AccountView.dataPtr (incSlotOf c metas sg j)) := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hLo : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg j).toNat := hInfo.1
  have hHi : (incSlotOf c metas sg j).toNat + 88 +
      (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo.2.1
  have hPD := dataPtr_toNat_of_lt (a := incSlotOf c metas sg j) (by omega)
  have hCommit := commitTx_writable_at_slot c metas sg sPost hWr hj rfl hndj
  have hValid : SpanValid (AccountView.dataPtr (incSlotOf c metas sg j)) EpochPool.size := by
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have h104 : EpochPool.size.toNat = 104 := rfl
    have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    exact ⟨by omega, by omega⟩
  have hPS := hSz
  unfold poolRecord
  simp only [Chain.acctOrEmpty, hCommit] at hPS ⊢
  rw [readChainAcctFromSlot_size] at hPS
  have hPS' : (sPost.readU64 (incSlotOf c metas sg j + ABI.accDataLenOffset)).toNat = EpochPool.size.toNat := hPS
  let codec : TypedStructCodec EpochPool := svm_codec EpochPool
  exact codec.readBytes_eq hValid fun idx hidx =>
    readChainAcctFromSlot_byte sPost (metas[j]'hj).key (incSlotOf c metas sg j)
      (c.acctOrEmpty (metas[j]'hj).key).executable idx (by
        rw [hPS']
        exact hidx)

theorem chkRecord_eq_read_slot {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hWr : metaIsWritable metas (metas[j]'hj).key = true)
    (hSz : ((commitTx c metas sg sPost).acctOrEmpty (metas[j]'hj).key).data.size = ReceiptCheckpoint.size.toNat) :
    chkRecord (commitTx c metas sg sPost) (metas[j]'hj).key =
      ReceiptCheckpoint.read sPost (AccountView.dataPtr (incSlotOf c metas sg j)) := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hLo : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg j).toNat := hInfo.1
  have hHi : (incSlotOf c metas sg j).toNat + 88 +
      (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo.2.1
  have hPD := dataPtr_toNat_of_lt (a := incSlotOf c metas sg j) (by omega)
  have hCommit := commitTx_writable_at_slot c metas sg sPost hWr hj rfl hndj
  have hValid : SpanValid (AccountView.dataPtr (incSlotOf c metas sg j)) ReceiptCheckpoint.size := by
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have h160 : ReceiptCheckpoint.size.toNat = 160 := rfl
    have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    exact ⟨by omega, by omega⟩
  have hPS := hSz
  unfold chkRecord
  simp only [Chain.acctOrEmpty, hCommit] at hPS ⊢
  rw [readChainAcctFromSlot_size] at hPS
  have hPS' : (sPost.readU64 (incSlotOf c metas sg j + ABI.accDataLenOffset)).toNat =
      ReceiptCheckpoint.size.toNat := hPS
  let codec : TypedStructCodec ReceiptCheckpoint := svm_codec ReceiptCheckpoint
  exact codec.readBytes_eq hValid fun idx hidx =>
    readChainAcctFromSlot_byte sPost (metas[j]'hj).key (incSlotOf c metas sg j)
      (c.acctOrEmpty (metas[j]'hj).key).executable idx (by
        rw [hPS']
        exact hidx)

theorem poolRecord_eq_read_pre {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = EpochPool.size.toNat) :
    poolRecord c (metas[j]'hj).key =
      EpochPool.read (serializeTx c metas sg ix pid) (AccountView.dataPtr (incSlotOf c metas sg j)) := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hValid := slot_spanValid (pid := pid) hB hj hndj hSz
  unfold poolRecord
  let codec : TypedStructCodec EpochPool := svm_codec EpochPool
  exact codec.readBytes_eq hValid fun idx hidx =>
    (hInfo.2.2.2.2.2.2.2.2.2 idx (by
      rw [hSz]
      exact hidx)).symm

theorem chkRecord_eq_read_pre {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {j : Nat} (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    (hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = ReceiptCheckpoint.size.toNat) :
    chkRecord c (metas[j]'hj).key =
      ReceiptCheckpoint.read (serializeTx c metas sg ix pid) (AccountView.dataPtr (incSlotOf c metas sg j)) := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hValid := slot_spanValid (pid := pid) hB hj hndj hSz
  unfold chkRecord
  let codec : TypedStructCodec ReceiptCheckpoint := svm_codec ReceiptCheckpoint
  exact codec.readBytes_eq hValid fun idx hidx =>
    (hInfo.2.2.2.2.2.2.2.2.2 idx (by
      rw [hSz]
      exact hidx)).symm

theorem pool_other_fields_eq {s0 sPost : SvmState} {p : Ptr}
    (hHi : p.toNat + 104 < 2 ^ 64)
    (hAgree : ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + 104 →
      ¬ (p.toNat + 56 ≤ x.toNat ∧ x.toNat < p.toNat + 64) → sPost.mem x = s0.mem x) :
    (EpochPool.read sPost p).magic = (EpochPool.read s0 p).magic ∧
    (EpochPool.read sPost p).cfg = (EpochPool.read s0 p).cfg ∧
    (EpochPool.read sPost p).target = (EpochPool.read s0 p).target ∧
    (EpochPool.read sPost p).epoch = (EpochPool.read s0 p).epoch ∧
    (EpochPool.read sPost p).epochMintCap = (EpochPool.read s0 p).epochMintCap ∧
    (EpochPool.read sPost p).totalMinted = (EpochPool.read s0 p).totalMinted := by
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hU32 : ∀ off : UInt64, off.toNat + 4 ≤ 56 →
      sPost.readU32 (p + off) = s0.readU32 (p + off) := fun off hoff => by
    have hA : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact readU32_eq_of_memEqRange (by omega) fun x ⟨h1, h2⟩ => hAgree x (by omega) (by omega) (by omega)
  have hU64 : ∀ off : UInt64, off.toNat + 8 ≤ 56 ∨ (64 ≤ off.toNat ∧ off.toNat + 8 ≤ 104) →
      sPost.readU64 (p + off) = s0.readU64 (p + off) := fun off hoff => by
    have hA : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x ⟨h1, h2⟩ =>
      hAgree x (by omega) (by omega) (by
        rcases hoff with h | h
        all_goals omega)
  have hPk : ∀ off : UInt64, off.toNat + 32 ≤ 56 ∨ (64 ≤ off.toNat ∧ off.toNat + 32 ≤ 104) →
      readPubkey sPost (p + off) = readPubkey s0 (p + off) := fun off hoff => by
    have hA : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact readPubkey_eq_of_memEqRange (by omega) fun x ⟨h1, h2⟩ =>
      hAgree x (by omega) (by omega) (by
        rcases hoff with h | h
        all_goals omega)
  exact ⟨hU32 EpochPool.magicOff (by decide), hPk EpochPool.cfgOff (Or.inl (by decide)),
    hPk EpochPool.targetOff (Or.inr ⟨by decide, by decide⟩), hU64 EpochPool.epochOff (Or.inl (by decide)),
    hU64 EpochPool.epochMintCapOff (Or.inl (by decide)),
    hU64 EpochPool.totalMintedOff (Or.inr ⟨by decide, by decide⟩)⟩

theorem slot_key_disj_data {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {sz : UInt64} (hSz : (c.acctOrEmpty (metas[i]'hi).key).data.size = sz.toNat) :
    AboveStack (AccountView.keyPtr (incSlotOf c metas sg j)) 32 ∧
    spansDisjoint (AccountView.dataPtr (incSlotOf c metas sg i)) sz
      (AccountView.keyPtr (incSlotOf c metas sg j)) 32 := by
  have hInfoI := serializeTx_slot_info c metas sg ix pid hB hi hndi
  have hInfoJ := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hLoJ : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg j).toNat := hInfoJ.1
  have hHiI : (incSlotOf c metas sg i).toNat + 88 +
      (c.acctOrEmpty (metas[i]'hi).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoI.2.1
  have hHiJ : (incSlotOf c metas sg j).toNat + 88 +
      (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoJ.2.1
  have hPDI := dataPtr_toNat_of_lt (a := incSlotOf c metas sg i) (by omega)
  have hKJ : (AccountView.keyPtr (incSlotOf c metas sg j)).toNat = (incSlotOf c metas sg j).toNat + 8 := by
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), h8]
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h32 : (32 : UInt64).toNat = 32 := rfl
  refine ⟨⟨by omega, by omega⟩, Classical.byContradiction fun hNot => ?_⟩
  unfold spansDisjoint at hNot
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  let m := max (AccountView.dataPtr (incSlotOf c metas sg i)).toNat
    (AccountView.keyPtr (incSlotOf c metas sg j)).toNat
  have hmLt : m < 2 ^ 64 := by omega
  have hmEq : (UInt64.ofNat m).toNat = m := UInt64.toNat_ofNat_of_lt' hmLt
  have hmI : inSlotFull (incSlotOf c metas sg i) (c.acctOrEmpty (metas[i]'hi).key).data.size (UInt64.ofNat m) := by
    unfold inSlotFull inSpanNat
    omega
  have hmJ : inSlotFull (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size (UInt64.ofNat m) := by
    unfold inSlotFull inSpanNat
    omega
  exact inSlotFull_disjoint_of_ne c metas sg ix pid hB hi hj hne hndi hndj hmJ hmI

theorem isLiveChkFor_of_rec {cfg : IncPoolCfg} {c : Chain} {k : Pubkey}
    (hEx : (c.accts k).isSome = true) (hOwn : (c.acctOrEmpty k).owner = cfg.incProg)
    (hSz : (c.acctOrEmpty k).data.size = ReceiptCheckpoint.size.toNat)
    (hMag : (chkRecord c k).magic = INC_CHK_MAGIC) (hCfg : (chkRecord c k).cfg = cfg.cfgKey)
    (hTgt : (chkRecord c k).target = cfg.targetKey) (hEp : (chkRecord c k).lastEpoch = cfg.epoch) :
    isLiveChkFor cfg c k := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hEx
  have hEq : chkRecord c k = ReceiptCheckpoint.readBytes a.data := by
    unfold chkRecord
    simp [Chain.acctOrEmpty, ha]
  exact ⟨a, ha, by simpa [Chain.acctOrEmpty, ha] using hOwn,
    by simpa [Chain.acctOrEmpty, ha] using hSz, hEq ▸ hMag, hEq ▸ hCfg, hEq ▸ hTgt, hEq ▸ hEp⟩

theorem isLivePoolFor_of_rec {cfg : IncPoolCfg} {c : Chain} {k : Pubkey}
    (hEx : (c.accts k).isSome = true) (hOwn : (c.acctOrEmpty k).owner = cfg.incProg)
    (hSz : (c.acctOrEmpty k).data.size = EpochPool.size.toNat)
    (hMag : (poolRecord c k).magic = INC_POOL_MAGIC) (hCfg : (poolRecord c k).cfg = cfg.cfgKey)
    (hTgt : (poolRecord c k).target = cfg.targetKey) (hEp : (poolRecord c k).epoch = cfg.epoch) :
    isLivePoolFor cfg c k := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hEx
  have hEq : poolRecord c k = EpochPool.readBytes a.data := by
    unfold poolRecord
    simp [Chain.acctOrEmpty, ha]
  exact ⟨⟨a, ha, by simpa [Chain.acctOrEmpty, ha] using hOwn,
    by simpa [Chain.acctOrEmpty, ha] using hSz, hEq ▸ hMag⟩, hCfg, hTgt, hEp⟩

theorem isSome_of_data_sz_pos {c : Chain} {k : Pubkey} (h : 0 < (c.acctOrEmpty k).data.size) :
    (c.accts k).isSome = true := by
  cases hA : c.accts k with
  | none =>
    have : (c.acctOrEmpty k).data.size = 0 := by simp [Chain.acctOrEmpty, hA]
    omega
  | some _ => rfl

theorem copy_kept {s t u s' : SvmState} {base sz off src : Ptr}
    (valid : SpanValid base sz) (fit : off.toNat + 32 ≤ sz.toNat)
    (above : AboveStack src 32) (disj : spansDisjoint base sz src 32)
    (hCopy : pubkeyCopy (base + off) src t = .ok () u)
    (hBefore : ∀ x : Ptr, inSpan src 32 x → t.mem x = s.mem x)
    (hAfter : ∀ x : Ptr, inSpan (base + off) 32 x → s'.mem x = u.mem x) :
    readPubkey s' (base + off) = readPubkey s src := by
  have hAddr := (valid.field_noWrap (off := off) (w := 32) fit).1
  have hDstFit : (base + off).toNat + 32 ≤ 2 ^ 64 := by
    have := valid.2
    omega
  have hApart : spansDisjoint (base + off) 32 src 32 := by
    unfold spansDisjoint at disj ⊢
    rw [hAddr]
    have h32 : (32 : UInt64).toNat = 32 := rfl
    omega
  exact (readPubkey_eq_of_memEqRange hDstFit fun x hx => hAfter x hx).trans
    ((copyPubkeyAt_spec valid fit hApart (Nat.le_of_lt above.2) hCopy).1.trans
      (readPubkey_eq_of_memEqRange (Nat.le_of_lt above.2) fun x hx => hBefore x hx))

end Percolator.Verify.TypedIncClaimOp2Bridge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimOp2Bridge."
