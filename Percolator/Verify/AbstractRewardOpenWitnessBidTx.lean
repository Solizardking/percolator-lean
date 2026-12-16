import Percolator.Verify.AbstractRewardOpenWitnessBidFwd
import Percolator.Verify.AbstractRewardOpenWitnessStart

/-!
Concrete `SubmitBid` (Op 2, `amount = 510`) transaction `wBidTx` on `wDb2`, its serialization
bounds (`wBid_bound`), and readback helpers for the Percolator Issue `#151` lifecycle witness.
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessBidTx

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardDbWorld
open Percolator.Verify.AbstractRewardOpenDefs
open Percolator.Verify.AbstractRewardOpenWitnessData
open Percolator.Verify.AbstractRewardOpenWitnessFixture
open Percolator.Verify.AbstractRewardOpenWitnessTrade
open Percolator.Verify.AbstractRewardOpenWitnessTxUtil
open Percolator.Verify.AbstractRewardOpenWitnessStart

def wBidIx : ByteArray := ByteArray.mk (#[2] ++ (u64ToLeBytes 510).toArray)

def wBidTx : RewardDbTxn :=
  { metas :=
      [ { key := wCfgKey, isWritable := false },
        { key := wEpKey, isWritable := true },
        { key := wBidRec, isWritable := true },
        { key := wBidder, isWritable := false },
        { key := wBidderTargetTok, isWritable := true },
        { key := wTargetEscrow, isWritable := true },
        { key := wTargetMint, isWritable := false },
        { key := splTokenProgId, isWritable := false } ]
    signers := [wBidder, wBidRec]
    ix := wBidIx }

theorem wBid_nd {j : Nat} (hj : j < wBidTx.metas.length) :
    ((txAccSpecs wDb2 wBidTx.metas wBidTx.signers)[j]'(txAccSpecs_length wDb2 wBidTx.metas
      wBidTx.signers ▸ hj)).isDup = false :=
  txNonDup_of_nodup (by decide) hj

theorem wBid_sz (m : TxAccMeta) (hm : m ∈ wBidTx.metas) :
    (wDb2.acctOrEmpty m.key).data.size ≤ 500 := by
  simp only [wBidTx, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (dbData wDb2 wCfgKey).size ≤ 500
    rw [wDb2_cfg_size]
    decide
  · change (dbData wDb2 wEpKey).size ≤ 500
    rw [wDb2_ep_size]
    decide
  · rw [wDb2_bidRec]
    have h : wBidRecData.size = 120 := baOfFn_size 120 _
    change wBidRecData.size ≤ 500
    omega
  · rw [wDb2_bidder]
    decide
  · rw [wDb2_bTT]
    have h : (wSplAcctData wTargetMint wBidder 510).size = 165 := baOfFn_size 165 _
    change (wSplAcctData wTargetMint wBidder 510).size ≤ 500
    omega
  · rw [wDb2_esc]
    have h : (wSplAcctData wTargetMint wRewAuth 0).size = 165 := baOfFn_size 165 _
    change (wSplAcctData wTargetMint wRewAuth 0).size ≤ 500
    omega
  · rw [wDb2_tMint]
    have h : wTargetMintData.size = 82 := baOfFn_size 82 _
    change wTargetMintData.size ≤ 500
    omega
  · rw [wDb2_splTok]
    decide

theorem wBid_bounds : AgaveTxBounds wDb2 wBidTx.metas wBidTx.signers wBidTx.ix :=
  txBounds_of_le500 (by decide) (by decide) wBid_sz

theorem wBid_bound : wBidTx.Bound wLayout2 wDb2 :=
  ⟨wBid_bounds, rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun _ => rfl, fun h => absurd h (by decide),
    fun h => absurd h (by decide), defaultCpiHandler_satisfies_cpiPolicyAgaveStrict wProgId⟩

noncomputable abbrev wBidS0 : SvmState := wBidTx.serialize wLayout2 wDb2
noncomputable abbrev wBidSlot (j : Nat) : AccountView := V wBidTx wDb2 j
noncomputable abbrev wBidIxSlice : LeanSVM.ByteSlice :=
  { ptr := afterAccsPtr ACC_MEM_LO (txAccSpecs wDb2 wBidTx.metas wBidTx.signers) + 8
    len := UInt64.ofNat wBidTx.ix.size }
noncomputable abbrev wBidProgPtr : Ptr :=
  afterAccsPtr ACC_MEM_LO (txAccSpecs wDb2 wBidTx.metas wBidTx.signers) + 8 +
    UInt64.ofNat wBidTx.ix.size

theorem baOfFn_readPk (n : Nat) (f : Nat → UInt8) (off : Nat) (h : off + 31 < n) :
    byteArrayReadPubkey (baOfFn n f) off =
      Pubkey.mk (fnU64 f off) (fnU64 f (off + 8)) (fnU64 f (off + 16)) (fnU64 f (off + 24)) := by
  unfold byteArrayReadPubkey
  rw [baOfFn_readU64 n f off (by omega), baOfFn_readU64 n f (off + 8) (by omega),
    baOfFn_readU64 n f (off + 16) (by omega), baOfFn_readU64 n f (off + 24) (by omega)]

theorem wBid_cfg_pk (off : UInt64) (ho : off.toNat + 32 ≤ 296) (pk : Pubkey)
    (hv : Pubkey.mk (fnU64 wCfgFn off.toNat) (fnU64 wCfgFn (off.toNat + 8))
      (fnU64 wCfgFn (off.toNat + 16)) (fnU64 wCfgFn (off.toNat + 24)) = pk) :
    readPubkey wBidS0 ((wBidSlot 0).dataPtr + off) = pk := by
  have hS : (wDb2.acctOrEmpty (wBidTx.metas[0]'(by decide)).key).data.size = 400 := wDb2_cfg_size
  dsimp only [wBidS0, wBidSlot]
  rw [txSlot_pk (L := wLayout2) wBid_bounds (j := 0) (by decide) (wBid_nd (by decide)) off (by omega)]
  have hEq : byteArrayReadPubkey (dbData wDb2 wCfgKey) off.toNat =
      byteArrayReadPubkey wCfgData off.toNat := by
    unfold byteArrayReadPubkey
    have hW (k : Nat) (hk : k + 8 ≤ 296) :
        byteArrayReadU64 (dbData wDb2 wCfgKey) k = byteArrayReadU64 wCfgData k :=
      byteArrayReadU64_eq_of_bytes fun i hi => wDb2_cfg_byte (Or.inl (by omega))
    rw [hW off.toNat (by omega), hW (off.toNat + 8) (by omega),
      hW (off.toNat + 16) (by omega), hW (off.toNat + 24) (by omega)]
  exact hEq.trans ((baOfFn_readPk 400 wCfgFn off.toNat (by omega)).trans hv)

theorem wBid_S0 : (wDb2.acctOrEmpty (wBidTx.metas[0]'(by decide)).key).data.size = 400 := wDb2_cfg_size
theorem wBid_S1 : (wDb2.acctOrEmpty (wBidTx.metas[1]'(by decide)).key).data.size = 112 := wDb2_ep_size
theorem wBid_S2 : (wDb2.acctOrEmpty (wBidTx.metas[2]'(by decide)).key).data.size = 120 := by
  change (wDb2.acctOrEmpty wBidRec).data.size = 120
  rw [wDb2_bidRec]
  change wBidRecData.size = 120
  unfold wBidRecData
  exact baOfFn_size 120 _
theorem wBid_S4 : (wDb2.acctOrEmpty (wBidTx.metas[4]'(by decide)).key).data.size = 165 := by
  change (wDb2.acctOrEmpty wBidderTargetTok).data.size = 165
  rw [wDb2_bTT]
  change (wSplAcctData wTargetMint wBidder 510).size = 165
  unfold wSplAcctData
  exact baOfFn_size 165 _
theorem wBid_S5 : (wDb2.acctOrEmpty (wBidTx.metas[5]'(by decide)).key).data.size = 165 := by
  change (wDb2.acctOrEmpty wTargetEscrow).data.size = 165
  rw [wDb2_esc]
  change (wSplAcctData wTargetMint wRewAuth 0).size = 165
  unfold wSplAcctData
  exact baOfFn_size 165 _
theorem wBid_S6 : (wDb2.acctOrEmpty (wBidTx.metas[6]'(by decide)).key).data.size = 82 := by
  change (wDb2.acctOrEmpty wTargetMint).data.size = 82
  rw [wDb2_tMint]
  change wTargetMintData.size = 82
  unfold wTargetMintData
  exact baOfFn_size 82 _

theorem wBid_rcDisjSlot (j : Nat) (hj : j < 8) (hne : 2 ≠ j) {p w : UInt64}
    (hp : (V wBidTx wDb2 j).toNat ≤ p.toNat ∧
      p.toNat + w.toNat ≤ (V wBidTx wDb2 j).toNat + 88 + (wDb2.acctOrEmpty (wBidTx.metas[j]'hj).key).data.size) :
    spansDisjoint (wBidSlot 2).dataPtr 120 p w := by
  dsimp only [wBidSlot]
  have hI2 := txSlot_info (L := wLayout2) wBid_bounds (j := 2) (by decide) (wBid_nd (by decide))
  have hS2 := wBid_S2
  have hD2 : (V wBidTx wDb2 2).dataPtr.toNat = (V wBidTx wDb2 2).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have h120 : (120 : UInt64).toNat = 120 := rfl
  exact txSlot_spansDisjoint wBid_bounds (i := 2) (j := j) (by decide) hj hne
    (wBid_nd (by decide)) (wBid_nd hj) ⟨by omega, by omega⟩ hp

theorem wBid_rcNotSlot (j : Nat) (hj : j < 8) (hne : 2 ≠ j) {w : UInt64}
    (hw : w.toNat ≤ 88 + (wDb2.acctOrEmpty (wBidTx.metas[j]'hj).key).data.size)
    {x : UInt64} (hx : inSpan (wBidSlot j) w x) : ¬ inSpan (wBidSlot 2).dataPtr 120 x :=
  not_inSpan_of_spansDisjoint (wBid_rcDisjSlot j hj hne ⟨Nat.le_refl _, by omega⟩) hx

theorem wBid_epDisjSlot (j : Nat) (hj : j < 8) (hne : 1 ≠ j)
    (hSz : 160 ≤ 88 + (wDb2.acctOrEmpty (wBidTx.metas[j]'hj).key).data.size)
    {x : UInt64} (hx : inSpan ((wBidSlot j).dataPtr + 64) 8 x) :
    ¬ inSpan (wBidSlot 1).dataPtr 112 x := by
  dsimp only [wBidSlot] at hx ⊢
  have hI1 := txSlot_info (L := wLayout2) wBid_bounds (j := 1) (by decide) (wBid_nd (by decide))
  have hS1 := wBid_S1
  have hI := txSlot_info (L := wLayout2) wBid_bounds hj (wBid_nd hj)
  have hD1 : (V wBidTx wDb2 1).dataPtr.toNat = (V wBidTx wDb2 1).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hDj : (V wBidTx wDb2 j).dataPtr.toNat = (V wBidTx wDb2 j).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hAj : ((V wBidTx wDb2 j).dataPtr + 64).toNat = (V wBidTx wDb2 j).dataPtr.toNat + 64 :=
    u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
  have h112 : (112 : UInt64).toNat = 112 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  exact not_inSpan_of_spansDisjoint (txSlot_spansDisjoint wBid_bounds (i := 1) (j := j)
    (by decide) hj hne (wBid_nd (by decide)) (wBid_nd hj) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩) hx

theorem wBid_kv (j : Nat) (hj : j < 8) : SpanValid (wBidSlot j).keyPtr 32 := by
  dsimp only [wBidSlot]
  have hI := txSlot_info (L := wLayout2) wBid_bounds hj (wBid_nd hj)
  have hSlo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hK : (V wBidTx wDb2 j).keyPtr.toNat = (V wBidTx wDb2 j).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have h32 : (32 : UInt64).toNat = 32 := rfl
  exact ⟨by omega, by omega⟩

theorem wBid_rcDisjK (j : Nat) (hj : j < 8) (hne : 2 ≠ j) :
    spansDisjoint (wBidSlot 2).dataPtr 120 (wBidSlot j).keyPtr 32 := by
  dsimp only [wBidSlot]
  have hI := txSlot_info (L := wLayout2) wBid_bounds hj (wBid_nd hj)
  have hK : (V wBidTx wDb2 j).keyPtr.toNat = (V wBidTx wDb2 j).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have h32 : (32 : UInt64).toNat = 32 := rfl
  exact wBid_rcDisjSlot j hj hne ⟨by omega, by omega⟩

theorem wBid_ix_prog_valid : SpanValid wBidIxSlice.ptr 9 ∧ SpanValid wBidProgPtr 32 := by
  have hNoW := wBid_bounds.2.2
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h9 : (9 : UInt64).toNat = 9 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hSlo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hLo8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by omega), h8]
  have hAft : (afterAccsPtr ACC_MEM_LO (txAccSpecs wDb2 wBidTx.metas wBidTx.signers)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs wDb2 wBidTx.metas wBidTx.signers) := by
    unfold afterAccsPtr accPtr
    change (ACC_MEM_LO + 8 + UInt64.ofNat (totalAccsBytes (txAccSpecs wDb2 wBidTx.metas wBidTx.signers))).toNat = _
    rw [u64_add_ofNat_toNat_noWrap (by omega), hLo8]
  have hIx8 : wBidIxSlice.ptr.toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs wDb2 wBidTx.metas wBidTx.signers) + 8 := by
    dsimp only [wBidIxSlice]
    rw [u64_add_toNat_noWrap (by omega), hAft, h8]
  have hIxSz : wBidTx.ix.size = 9 := rfl
  have hP : wBidProgPtr.toNat = wBidIxSlice.ptr.toNat + 9 := by
    dsimp only [wBidProgPtr, wBidIxSlice] at hIx8 ⊢
    exact u64_add_ofNat_toNat_noWrap (k := 9) (by omega)
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

end Percolator.Verify.AbstractRewardOpenWitnessBidTx

#print axioms Percolator.Verify.AbstractRewardOpenWitnessBidTx.wBid_bound
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessBidTx."
