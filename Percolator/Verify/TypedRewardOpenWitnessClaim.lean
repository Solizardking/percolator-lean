import Percolator.Verify.TypedRewardOpenWitnessFixture
import Percolator.Verify.TypedRewardOpenWitnessStart

/-!
Transaction bounds and non-duplicate slot readback helpers for the concrete real-funding
`StartEpoch` witness transaction `wStartTx` on `wDb1`.
-/

namespace Percolator.Verify.TypedRewardOpenWitnessClaim

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace Percolator.Verify.TypedRewardLinkedDefs
open Percolator.Verify.TypedRewardOpenWitnessData Percolator.Verify.TypedRewardOpenWitnessTrade
open Percolator.Verify.TypedRewardOpenWitnessFixture Percolator.Verify.TypedRewardOpenWitnessSpl
open Percolator.Verify.TypedRewardOpenWitnessMarshal

private theorem findKeyIdx_none_of_not_mem (k : Pubkey) :
    ∀ xs : List Pubkey, k ∉ xs → findKeyIdx k xs = none := by
  intro xs
  induction xs with
  | nil =>
    intro _
    rfl
  | cons x rest ih =>
    intro h
    simp only [List.mem_cons, not_or] at h
    unfold findKeyIdx
    have hne' : (x == k) = false := beq_false_of_ne (Ne.symm h.1)
    simp [hne', ih h.2]

private theorem txAccSpecsAux_isDup_false (c : Chain) (allMetas : List TxAccMeta)
    (signers : List Pubkey) :
    ∀ (seenRev : List Pubkey) (ms : List TxAccMeta),
      (ms.map TxAccMeta.key).Nodup → (∀ m ∈ ms, m.key ∉ seenRev) →
      ∀ j (hj : j < ms.length),
        ((txAccSpecsAux c allMetas signers seenRev ms)[j]'(by
          rw [txAccSpecsAux_length]
          exact hj)).isDup = false := by
  intro seenRev ms
  induction ms generalizing seenRev with
  | nil =>
    intro _ _ j hj
    cases hj
  | cons m rest ih =>
    intro hnd hdisj j hj
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hN : findKeyIdx m.key seenRev.reverse = none :=
      findKeyIdx_none_of_not_mem m.key seenRev.reverse (by
        rw [List.mem_reverse]
        exact hdisj m (by simp))
    cases j with
    | zero =>
      dsimp only [txAccSpecsAux]
      rw [hN]
      rfl
    | succ j' =>
      dsimp only [txAccSpecsAux]
      exact ih (m.key :: seenRev) hnd.2 (fun x hx => by
        simp only [List.mem_cons, not_or]
        refine ⟨?_, hdisj x (by simp [hx])⟩
        intro heq
        exact hnd.1 (heq ▸ List.mem_map_of_mem hx)) j' (Nat.lt_of_succ_lt_succ hj)

theorem wStart_nd {j : Nat} (hj : j < wStartTx.metas.length) :
    ((txAccSpecs wDb1 wStartTx.metas wStartTx.signers)[j]'(by
      rw [txAccSpecs_length]
      exact hj)).isDup = false :=
  txAccSpecsAux_isDup_false wDb1 wStartTx.metas wStartTx.signers [] wStartTx.metas
    (by decide) (fun _ _ => by simp) j hj

private theorem wDb1_meta_size_le (m : TxAccMeta) (hm : m ∈ wStartTx.metas) :
    (wDb1.acctOrEmpty m.key).data.size ≤ 500 := by
  have hUnch {k : Pubkey} (h1 : k ≠ wDexKey) (h2 : k ≠ wMktKey) (h3 : k ≠ wPflL) (h4 : k ≠ wPflS)
      (hLe : (wDb0.acctOrEmpty k).data.size ≤ 500) : (wDb1.acctOrEmpty k).data.size ≤ 500 := by
    rw [wDb1_acctOrEmpty_eq h1 h2 h3 h4]
    exact hLe
  have hEmpty {k : Pubkey} (h : wAccts0 k = none) : (wDb0.acctOrEmpty k).data.size ≤ 500 := by
    unfold Chain.acctOrEmpty wDb0
    dsimp only
    rw [h]
    exact Nat.zero_le _
  have hNone {k : Pubkey} (h0 : k ≠ wCfgKey ∧ k ≠ wEpKey ∧ k ≠ wBidRec ∧ k ≠ wDexKey ∧
      k ≠ wMktKey ∧ k ≠ wPflL ∧ k ≠ wPflS ∧ k ≠ wQuoteMint ∧ k ≠ wTargetMint ∧
      k ≠ wDexVault ∧ k ≠ wQuoteVault ∧ k ≠ wTargetEscrow ∧ k ≠ wBidder ∧
      k ≠ wBidderTargetTok ∧ k ≠ wBidderQuoteTok) : wAccts0 k = none := by
    rcases h0 with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩
    unfold wAccts0
    rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5,
      ite_eq_right c6, ite_eq_right c7, ite_eq_right c8, ite_eq_right c9, ite_eq_right c10,
      ite_eq_right c11, ite_eq_right c12, ite_eq_right c13, ite_eq_right c14, ite_eq_right c15]
  have hBa {k : Pubkey} {o : Pubkey} {n : Nat} {f : Nat → UInt8}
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
    dsimp only
    rw [hd']
    exact sd'.symm ▸ by decide
  · obtain ⟨m', hm', -, sm', -⟩ := wDb1_mkt_ex
    unfold Chain.acctOrEmpty
    dsimp only
    rw [hm']
    exact sm'.symm ▸ by decide
  · exact hUnch (by decide) (by decide) (by decide) (by decide) (hEmpty (hNone (by decide)))
  · exact hBa (by decide) (by decide) (by decide) (by decide) wDb0_acct_qMint (by decide)
  · exact hBa (by decide) (by decide) (by decide) (by decide) wDb0_acct_dv (by decide)
  · exact hBa (by decide) (by decide) (by decide) (by decide) wDb0_acct_qv (by decide)
  · exact hUnch (by decide) (by decide) (by decide) (by decide) (hEmpty (hNone (by decide)))
  · exact hUnch (by decide) (by decide) (by decide) (by decide) (hEmpty (hNone (by decide)))

private theorem stride_le_of_dataLen (s : SerializedAccSpec) (h : s.dataLen.toNat ≤ 500) :
    s.stride.toNat ≤ 11000 := by
  unfold SerializedAccSpec.stride
  cases s.isDup with
  | true =>
    simp only [↓reduceIte]
    decide
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hAnd : ((s.dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat ≤
        (s.dataLen + ABI.accStrideRoundAdd).toNat := by
      rw [UInt64.toNat_and]
      exact Nat.and_le_left
    have hR : ABI.accStrideRoundAdd.toNat = 10343 := by decide
    have hAdd : (s.dataLen + ABI.accStrideRoundAdd).toNat = s.dataLen.toNat + 10343 := by
      rw [u64_add_toNat_noWrap (by omega), hR]
    omega

private theorem totalAccsBytes_le (c : Chain) (allMetas : List TxAccMeta) (signers : List Pubkey) :
    ∀ (seenRev : List Pubkey) (ms : List TxAccMeta),
      (∀ m ∈ ms, (c.acctOrEmpty m.key).data.size ≤ 500) →
      totalAccsBytes (txAccSpecsAux c allMetas signers seenRev ms) ≤ ms.length * 11000 := by
  intro seenRev ms
  induction ms generalizing seenRev with
  | nil =>
    intro _
    exact Nat.zero_le _
  | cons m rest ih =>
    intro hSz
    unfold txAccSpecsAux totalAccsBytes
    have hRest := ih (m.key :: seenRev) (fun x hx => hSz x (by simp [hx]))
    have hHead : (match findKeyIdx m.key seenRev.reverse with
        | some j => ({ isDup := true, dupIdx := UInt8.ofNat j } : SerializedAccSpec)
        | none =>
          let a := c.acctOrEmpty m.key
          { isDup := false, dupIdx := ABI.nonDupMarker,
            isSigner := if signers.contains m.key then 1 else 0,
            isWritable := if metaIsWritable allMetas m.key then 1 else 0,
            isExecutable := if a.executable then 1 else 0,
            key := m.key, owner := a.owner, lamports := a.lamports,
            dataLen := UInt64.ofNat a.data.size }).stride.toNat ≤ 11000 := by
      cases findKeyIdx m.key seenRev.reverse with
      | some j =>
        simp only [SerializedAccSpec.stride, ↓reduceIte]
        decide
      | none =>
        refine stride_le_of_dataLen _ ?_
        have hm := hSz m (by simp)
        change (UInt64.ofNat (c.acctOrEmpty m.key).data.size).toNat ≤ 500
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        exact hm
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [Nat.add_comm (rest.length * 11000) 11000]
    exact Nat.add_le_add hHead hRest

theorem wStart_bounds : AgaveTxBounds wDb1 wStartTx.metas wStartTx.signers wStartTx.ix := by
  refine ⟨by decide, fun m hm => ?_, ?_⟩
  · have h := wDb1_meta_size_le m hm
    have hR : ABI.accStrideRoundAdd.toNat = 10343 := by decide
    omega
  · have hT := totalAccsBytes_le wDb1 wStartTx.metas wStartTx.signers [] wStartTx.metas
      wDb1_meta_size_le
    have hLen : wStartTx.metas.length = 10 := rfl
    have hIx : wStartTx.ix.size = 1 := rfl
    have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
    change ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs wDb1 wStartTx.metas wStartTx.signers) +
      8 + wStartTx.ix.size + 32 < 2 ^ 64
    unfold txAccSpecs
    omega

theorem wStart_bound : wStartTx.Bound wLayout0 wDb1 :=
  ⟨wStart_bounds, rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), defaultCpiHandler_satisfies_cpiPolicyAgaveStrict wProgId⟩

noncomputable def wSpecs : List SerializedAccSpec := txAccSpecs wDb1 wStartTx.metas wStartTx.signers
noncomputable def wSPre : SvmState := serializeTx wDb1 wStartTx.metas wStartTx.signers wStartTx.ix wProgId
noncomputable def wS0 : SvmState := serializeLinked wStartTx wLayout0 wCoreProg wDb1
noncomputable def wSlot (j : Nat) : AccountView := accPtr ACC_MEM_LO wSpecs j

theorem wS0_mem : wS0.mem = wSPre.mem := rfl
theorem wS0_priv : wS0.callerSlotPrivileges = wSPre.callerSlotPrivileges := rfl
theorem wS0_readU64 (p : Ptr) : wS0.readU64 p = wSPre.readU64 p := rfl
theorem wS0_readU32 (p : Ptr) : wS0.readU32 p = wSPre.readU32 p := rfl
theorem wS0_readPk (p : Ptr) : readPubkey wS0 p = readPubkey wSPre p := rfl

theorem wSlot_info {j : Nat} (hj : j < wStartTx.metas.length) :
    let p := wSlot j
    let acct := wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key
    ACC_MEM_LO.toNat ≤ p.toNat ∧
    p.toNat + 88 + acct.data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 ∧
    wSPre.mem p = ABI.nonDupMarker ∧
    readPubkey wSPre p.keyPtr = (wStartTx.metas[j]'hj).key ∧
    readPubkey wSPre p.ownerPtr = acct.owner ∧
    wSPre.readU64 (p + ABI.accLamportsOffset) = acct.lamports ∧
    wSPre.readU64 (p + ABI.accDataLenOffset) = UInt64.ofNat acct.data.size ∧
    (wSPre.mem (p + ABI.accIsSignerOffset) ≠ 0 ↔ (wStartTx.metas[j]'hj).key ∈ wStartTx.signers) ∧
    (wSPre.mem (p + ABI.accIsWritableOffset) ≠ 0 ↔
      metaIsWritable wStartTx.metas (wStartTx.metas[j]'hj).key = true) ∧
    (∀ i : Nat, i < acct.data.size →
      wSPre.mem (p.dataPtr + UInt64.ofNat i) = byteArrayRead acct.data i) :=
  serializeTx_slot_info wDb1 wStartTx.metas wStartTx.signers wStartTx.ix wProgId
    wStart_bounds hj (wStart_nd hj)

theorem wSlot_u64 {j : Nat} (hj : j < wStartTx.metas.length) (off : Nat)
    (hfit : off + 8 ≤ (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data.size) :
    wS0.readU64 ((wSlot j).dataPtr + UInt64.ofNat off) =
      byteArrayReadU64 (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data off := by
  rw [wS0_readU64]
  exact serializeTx_slot_readU64 wDb1 wStartTx.metas wStartTx.signers wStartTx.ix wProgId
    wStart_bounds hj (wStart_nd hj) off hfit

theorem wSlot_u32 {j : Nat} (hj : j < wStartTx.metas.length) (off : Nat)
    (hfit : off + 4 ≤ (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data.size) :
    wS0.readU32 ((wSlot j).dataPtr + UInt64.ofNat off) =
      byteArrayReadU32 (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data off := by
  rw [wS0_readU32]
  exact serializeTx_slot_readU32 wDb1 wStartTx.metas wStartTx.signers wStartTx.ix wProgId
    wStart_bounds hj (wStart_nd hj) off hfit

theorem wSlot_pk {j : Nat} (hj : j < wStartTx.metas.length) (off : Nat)
    (hfit : off + 32 ≤ (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data.size) :
    readPubkey wS0 ((wSlot j).dataPtr + UInt64.ofNat off) =
      byteArrayReadPubkey (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data off := by
  rw [wS0_readPk]
  exact serializeTx_slot_readPubkey wDb1 wStartTx.metas wStartTx.signers wStartTx.ix wProgId
    wStart_bounds hj (wStart_nd hj) off hfit

theorem wSlot_u8 {j : Nat} (hj : j < wStartTx.metas.length) (off : Nat)
    (hfit : off < (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data.size) :
    wS0.mem ((wSlot j).dataPtr + UInt64.ofNat off) =
      byteArrayRead (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data off := by
  rw [wS0_mem]
  exact (wSlot_info hj).2.2.2.2.2.2.2.2.2 off hfit

theorem wSlot_disj {i j : Nat} (hi : i < wStartTx.metas.length) (hj : j < wStartTx.metas.length)
    (hne : i ≠ j) :
    (wSlot i).toNat + 88 + (wS0.readU64 (wSlot i + ABI.accDataLenOffset)).toNat ≤ (wSlot j).toNat ∨
    (wSlot j).toNat + 88 + (wS0.readU64 (wSlot j + ABI.accDataLenOffset)).toNat ≤ (wSlot i).toNat := by
  have hD := serializeTx_nonDup_disj_slots wDb1 wStartTx.metas wStartTx.signers wStartTx.ix wProgId
    wStart_bounds hi hj hne (wStart_nd hi) (wStart_nd hj)
  have hLi := (wSlot_info hi).2.2.2.2.2.2.1
  have hLj := (wSlot_info hj).2.2.2.2.2.2.1
  have hSi := wDb1_meta_size_le _ (List.getElem_mem hi)
  have hSj := wDb1_meta_size_le _ (List.getElem_mem hj)
  rw [wS0_readU64, wS0_readU64, hLi, hLj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  dsimp only [wSlot, wSpecs]
  omega

theorem wSlot_inAccMem {j : Nat} (hj : j < wStartTx.metas.length) : inAccMem (wSlot j) 88 := by
  have hI := wSlot_info hj
  have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact ⟨by omega, by omega⟩

theorem wSlot_lenBound {j : Nat} (hj : j < wStartTx.metas.length) :
    (wSlot j).dataPtr.toNat + (wS0.readU64 (wSlot j + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
    wS0.readU64 (wSlot j + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := by
  have hI := wSlot_info hj
  have hSz := wDb1_meta_size_le _ (List.getElem_mem hj)
  have hD0 : (wSlot j).dataPtr.toNat = (wSlot j).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  rw [wS0_readU64, hI.2.2.2.2.2.2.1]
  have hLt : (UInt64.ofNat (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data.size).toNat =
      (wDb1.acctOrEmpty (wStartTx.metas[j]'hj).key).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  refine ⟨by
    have hM : MAX_PERMITTED_DATA_INCREASE.toNat = ABI.maxPermittedDataIncrease.toNat := rfl
    omega, ?_⟩
  change (UInt64.ofNat _).toNat ≤ MAX_ACCOUNT_DATA_LEN.toNat
  have hMax : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
  omega

end Percolator.Verify.TypedRewardOpenWitnessClaim

#print axioms Percolator.Verify.TypedRewardOpenWitnessClaim.wStart_bound
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessClaim."
