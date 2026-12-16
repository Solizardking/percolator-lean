import Percolator.Verify.AbstractRewardOpenWitnessStartPre
import Percolator.Verify.AbstractRewardOpenWitnessTxUtil
import Percolator.Verify.AbstractRewardOpenWitnessTrade

/-!
Transaction bounds, `ValidSerializedInput`, `CallerAccount`, and slot readback helpers for the
concrete real-funding `StartEpoch` witness transaction `wStartTx` on `wDb1`.
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessStartTx

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace
open Percolator.Verify.AbstractRewardDbWorld
open Percolator.Verify.AbstractRewardOpenDefs
open Percolator.Verify.AbstractRewardOpenWitnessData
open Percolator.Verify.AbstractRewardOpenWitnessFixture
open Percolator.Verify.AbstractRewardOpenWitnessTrade
open Percolator.Verify.AbstractRewardOpenWitnessTxUtil

theorem wDb1_cfg : wDb1.acctOrEmpty wCfgKey = mkAcct wCfgKey wProgId wCfgData :=
  (wDb1_acctOrEmpty_eq (by decide) (by decide) (by decide) (by decide)).trans wDb0_acct_cfg
theorem wDb1_ep : wDb1.acctOrEmpty wEpKey = mkAcct wEpKey wProgId wEpData :=
  (wDb1_acctOrEmpty_eq (by decide) (by decide) (by decide) (by decide)).trans wDb0_acct_ep
theorem wDb1_mint : wDb1.acctOrEmpty wQuoteMint = mkAcct wQuoteMint splTokenProgId wQuoteMintData :=
  (wDb1_acctOrEmpty_eq (by decide) (by decide) (by decide) (by decide)).trans wDb0_acct_qMint
theorem wDb1_dv : wDb1.acctOrEmpty wDexVault =
    mkAcct wDexVault splTokenProgId (wSplAcctData wQuoteMint wDexVault 1000) :=
  (wDb1_acctOrEmpty_eq (by decide) (by decide) (by decide) (by decide)).trans wDb0_acct_dv
theorem wDb1_qv : wDb1.acctOrEmpty wQuoteVault =
    mkAcct wQuoteVault splTokenProgId (wSplAcctData wQuoteMint wRewAuth 10) :=
  (wDb1_acctOrEmpty_eq (by decide) (by decide) (by decide) (by decide)).trans wDb0_acct_qv

theorem wStart_nd {j : Nat} (hj : j < wStartTx.metas.length) :
    ((txAccSpecs wDb1 wStartTx.metas wStartTx.signers)[j]'(by
      rw [txAccSpecs_length]
      exact hj)).isDup = false :=
  txNonDup_of_nodup (by decide) hj

private theorem wDb1_meta_size_le (m : TxAccMeta) (hm : m ∈ wStartTx.metas) :
    (wDb1.acctOrEmpty m.key).data.size ≤ 500 := by
  have hUnch {k : Pubkey} (h1 : k ≠ wDexKey) (h2 : k ≠ wMktKey) (h3 : k ≠ wPflL) (h4 : k ≠ wPflS)
      (hLe : (wDb0.acctOrEmpty k).data.size ≤ 500) : (wDb1.acctOrEmpty k).data.size ≤ 500 :=
    (wDb1_acctOrEmpty_eq h1 h2 h3 h4).symm ▸ hLe
  have hBa {k o : Pubkey} {n : Nat} {f : Nat → UInt8}
      (h1 : k ≠ wDexKey) (h2 : k ≠ wMktKey) (h3 : k ≠ wPflL) (h4 : k ≠ wPflS)
      (hA : wDb0.acctOrEmpty k = mkAcct k o (baOfFn n f)) (hn : n ≤ 500) :
      (wDb1.acctOrEmpty k).data.size ≤ 500 := by
    rw [wDb1_acctOrEmpty_eq h1 h2 h3 h4, hA]
    exact (baOfFn_size n f).symm ▸ hn
  simp only [wStartTx, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hBa (by decide) (by decide) (by decide) (by decide) wDb0_acct_cfg (by decide)
  · exact hBa (by decide) (by decide) (by decide) (by decide) wDb0_acct_ep (by decide)
  · obtain ⟨d', hd', -, sd', -⟩ := wDb1_dex_ex
    unfold Chain.acctOrEmpty
    rw [hd']
    exact sd'.symm ▸ by decide
  · obtain ⟨m', hm', -, sm', -⟩ := wDb1_mkt_ex
    unfold Chain.acctOrEmpty
    rw [hm']
    exact sm'.symm ▸ by decide
  · exact hUnch (by decide) (by decide) (by decide) (by decide) (by
      rw [show wDb0.acctOrEmpty wRewAuth =
        { key := wRewAuth, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty } from rfl]
      decide)
  · exact hBa (by decide) (by decide) (by decide) (by decide) wDb0_acct_qMint (by decide)
  · exact hBa (by decide) (by decide) (by decide) (by decide) wDb0_acct_dv (by decide)
  · exact hBa (by decide) (by decide) (by decide) (by decide) wDb0_acct_qv (by decide)
  · exact hUnch (by decide) (by decide) (by decide) (by decide) (by
      rw [show wDb0.acctOrEmpty splTokenProgId =
        { key := splTokenProgId, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty } from rfl]
      decide)
  · exact hUnch (by decide) (by decide) (by decide) (by decide) (by
      rw [show wDb0.acctOrEmpty wCoreProg =
        { key := wCoreProg, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty } from rfl]
      decide)

theorem wStart_bounds : AgaveTxBounds wDb1 wStartTx.metas wStartTx.signers wStartTx.ix :=
  txBounds_of_le500 (by decide) (by decide) wDb1_meta_size_le

theorem wStart_bound : wStartTx.Bound wLayout0 wDb1 :=
  ⟨wStart_bounds, rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), defaultCpiHandler_satisfies_cpiPolicyAgaveStrict wProgId⟩

noncomputable def wSpecs : List SerializedAccSpec := txAccSpecs wDb1 wStartTx.metas wStartTx.signers
noncomputable def wSPre : SvmState := wStartTx.serialize wLayout0 wDb1
noncomputable def wS0 : SvmState := serializeLinked wStartTx wLayout0 wCoreProg wDb1
noncomputable abbrev wSlot (j : Nat) : AccountView := V wStartTx wDb1 j

theorem wS0_mem : wS0.mem = wSPre.mem := serializeLinked_mem wStartTx wLayout0 wCoreProg wDb1
theorem wS0_priv : wS0.callerSlotPrivileges = wSPre.callerSlotPrivileges := rfl
theorem wS0_readU64 (p : Ptr) : wS0.readU64 p = wSPre.readU64 p := rfl
theorem wS0_readU32 (p : Ptr) : wS0.readU32 p = wSPre.readU32 p := rfl
theorem wS0_readPk (p : Ptr) : readPubkey wS0 p = readPubkey wSPre p := rfl

theorem wSlot_info {j : Nat} (hj : j < wStartTx.metas.length) :
    ACC_MEM_LO.toNat ≤ (wSlot j).toNat ∧
    (wSlot j).toNat + 88 + (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 ∧
    wSPre.mem (wSlot j) = ABI.nonDupMarker ∧
    accKey wSPre (wSlot j) = (wStartTx.metas[j]'hj).key ∧
    accOwner wSPre (wSlot j) = (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).owner ∧
    wSPre.readU64 (wSlot j + ABI.accLamportsOffset) =
      (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).lamports ∧
    wSPre.readU64 (wSlot j + ABI.accDataLenOffset) =
      UInt64.ofNat (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data.size ∧
    (wSPre.mem (wSlot j + ABI.accIsSignerOffset) ≠ 0 ↔
      (wStartTx.metas[j]'hj).key ∈ wStartTx.signers) ∧
    (wSPre.mem (wSlot j + ABI.accIsWritableOffset) ≠ 0 ↔
      metaIsWritable wStartTx.metas (wStartTx.metas[j]'hj).key = true) ∧
    (∀ off, off < (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data.size →
      wSPre.mem ((wSlot j).dataPtr + UInt64.ofNat off) =
        byteArrayRead (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data off) :=
  txSlot_info (L := wLayout0) wStart_bounds hj (wStart_nd hj)

theorem wSlot_key {j : Nat} (hj : j < wStartTx.metas.length) :
    accKey wS0 (wSlot j) = (wStartTx.metas[j]'hj).key := by
  unfold accKey
  rw [wS0_readPk]
  exact (wSlot_info hj).2.2.2.1

theorem wSlot_own {j : Nat} (hj : j < wStartTx.metas.length) :
    accOwner wS0 (wSlot j) = (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).owner := by
  unfold accOwner
  rw [wS0_readPk]
  exact (wSlot_info hj).2.2.2.2.1

theorem wSlot_len {j : Nat} (hj : j < wStartTx.metas.length) :
    wS0.readU64 (wSlot j + ABI.accDataLenOffset) =
      UInt64.ofNat (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data.size := by
  rw [wS0_readU64]
  exact (wSlot_info hj).2.2.2.2.2.2.1

theorem wSlot_u64 {j : Nat} (hj : j < wStartTx.metas.length) (off : UInt64)
    (hfit : off.toNat + 8 ≤ (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data.size) :
    wS0.readU64 ((wSlot j).dataPtr + off) = dbWord wDb1 (wStartTx.metas[j]'hj).key off := by
  rw [wS0_readU64]
  exact txSlot_u64 (L := wLayout0) wStart_bounds hj (wStart_nd hj) off hfit

theorem wSlot_u32 {j : Nat} (hj : j < wStartTx.metas.length) (off : UInt64)
    (hfit : off.toNat + 4 ≤ (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data.size) :
    wS0.readU32 ((wSlot j).dataPtr + off) =
      byteArrayReadU32 (dbData wDb1 (wStartTx.metas[j]'hj).key) off.toNat := by
  rw [wS0_readU32]
  exact txSlot_u32 (L := wLayout0) wStart_bounds hj (wStart_nd hj) off hfit

theorem wSlot_pk {j : Nat} (hj : j < wStartTx.metas.length) (off : UInt64)
    (hfit : off.toNat + 32 ≤ (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data.size) :
    readPubkey wS0 ((wSlot j).dataPtr + off) =
      byteArrayReadPubkey (dbData wDb1 (wStartTx.metas[j]'hj).key) off.toNat := by
  rw [wS0_readPk]
  exact txSlot_pk (L := wLayout0) wStart_bounds hj (wStart_nd hj) off hfit

theorem wSlot_u8 {j : Nat} (hj : j < wStartTx.metas.length) (off : UInt64)
    (hfit : off.toNat < (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data.size) :
    wS0.mem ((wSlot j).dataPtr + off) = dbByte wDb1 (wStartTx.metas[j]'hj).key off := by
  rw [wS0_mem]
  exact txSlot_u8 (L := wLayout0) wStart_bounds hj (wStart_nd hj) off hfit

theorem wSlot_disj {i j : Nat} (hi : i < wStartTx.metas.length) (hj : j < wStartTx.metas.length) (hne : i ≠ j) :
    (wSlot i).toNat + 88 + (wS0.readU64 (wSlot i + ABI.accDataLenOffset)).toNat ≤ (wSlot j).toNat ∨
    (wSlot j).toNat + 88 + (wS0.readU64 (wSlot j + ABI.accDataLenOffset)).toNat ≤ (wSlot i).toNat := by
  have hD := txSlot_disj wStart_bounds hi hj hne (wStart_nd hi) (wStart_nd hj)
  have hSi := wDb1_meta_size_le _ (List.getElem_mem hi)
  have hSj := wDb1_meta_size_le _ (List.getElem_mem hj)
  rw [wS0_readU64, wS0_readU64, (wSlot_info hi).2.2.2.2.2.2.1, (wSlot_info hj).2.2.2.2.2.2.1,
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact hD

theorem wSlot_inAccMem {j : Nat} (hj : j < wStartTx.metas.length) : inAccMem (wSlot j) 88 :=
  txSlot_slotInAcc (L := wLayout0) wStart_bounds hj (wStart_nd hj) (Nat.le_add_right _ _)

theorem wSlot_lenBound {j : Nat} (hj : j < wStartTx.metas.length) :
    (wSlot j).dataPtr.toNat + (wS0.readU64 (wSlot j + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
    wS0.readU64 (wSlot j + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := by
  have hI := wSlot_info hj
  have hSz := wDb1_meta_size_le _ (List.getElem_mem hj)
  have hD0 : (wSlot j).dataPtr.toNat = (wSlot j).toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  rw [wS0_readU64, hI.2.2.2.2.2.2.1]
  have hLt : (UInt64.ofNat (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data.size).toNat =
      (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hM : MAX_PERMITTED_DATA_INCREASE.toNat = ABI.maxPermittedDataIncrease.toNat := rfl
  have hMax : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
  refine ⟨by omega, ?_⟩
  change (UInt64.ofNat _).toNat ≤ MAX_ACCOUNT_DATA_LEN.toNat
  omega

private theorem validAccSlot_of_mem_eq {s1 s2 : SvmState} {p : Ptr} {spec : SerializedAccSpec}
    (hm : s1.mem = s2.mem) (h : ValidAccSlot s1 p spec) : ValidAccSlot s2 p spec := by
  have hU8 (q : Ptr) : s2.readU8 q = s1.readU8 q := by
    unfold SvmState.readU8
    rw [hm]
  have hU64 (q : Ptr) : s2.readU64 q = s1.readU64 q := by
    unfold SvmState.readU64 SvmState.readU32
    rw [hm]
  have hPk (q : Ptr) : readPubkey s2 q = readPubkey s1 q := by
    unfold readPubkey
    rw [hU64, hU64, hU64, hU64]
  unfold ValidAccSlot at h ⊢
  cases hd : spec.isDup with
  | true =>
    simp only [hd, ↓reduceIte, hU8] at h ⊢
    exact h
  | false =>
    simp only [hd, Bool.false_eq_true, ↓reduceIte, hU8, hPk, hU64] at h ⊢
    exact h

theorem wValid : ValidSerializedInput wS0 ACC_MEM_LO wSpecs (UInt64.ofNat wStartTx.ix.size) := by
  have hv : ValidSerializedInput wSPre ACC_MEM_LO wSpecs (UInt64.ofNat wStartTx.ix.size) :=
    txValid (L := wLayout0) (c := wDb1) (tx := wStartTx) wStart_bounds
  exact ⟨hv.aboveAccLo, hv.noWrap, hv.lenLt64, (wS0_readU64 _).trans hv.numAccsEq,
    fun k hk => validAccSlot_of_mem_eq wS0_mem.symm (hv.slotsValid k hk),
    (wS0_readU64 _).trans hv.ixLenEq⟩

theorem wSlot_callerAccount {j : Nat} (hj : j < 10) : CallerAccount wS0 (wSlot j) := by
  have h := txSlot_callerAccount (L := wLayout0) (c := wDb1) (tx := wStartTx)
    wStart_bounds (fun _ hk => wStart_nd hk) hj
  exact ⟨h.1, h.2.1, wS0_priv ▸ h.2.2⟩

theorem wSlot_cw {j : Nat} (hj : j < 10)
    (hw : metaIsWritable wStartTx.metas (wStartTx.metas[j]'hj).key = true) :
    SplTokenSpecs.accCallerWritable wS0 (wSlot j) = true :=
  (SplTokenSpecs.accCallerWritable_iff_metaIsWritable wDb1 wStartTx.metas wStartTx.signers
    wStartTx.ix wProgId wStart_bounds (sMid := wS0) wS0_priv hj (wStart_nd hj)).mpr hw

theorem wSlot_next {k : Nat} (hk : k < 10) :
    AccountView.nextCursor (wSlot k) wS0 = .ok (wSlot (k + 1)) wS0 :=
  wValid.nextCursor_at (k := k) (by
    rw [wSpecs, txAccSpecs_length]
    exact hk)

end Percolator.Verify.AbstractRewardOpenWitnessStartTx

#print axioms Percolator.Verify.AbstractRewardOpenWitnessStartTx.wStart_bound
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessStartTx."
