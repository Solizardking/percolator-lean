import Percolator.Verify.AbstractIncClaimStory
import Percolator.Verify.AbstractCpiWitnessKit
import LeanSVM.Verify.Hygiene

/-!
  `Percolator.Verify.AbstractIncClaimWitness` — Concrete kernel-verified non-vacuity witness for
  two-LP `InitEpochPool`, `SubmitReceipt`, and `ClaimEpoch` liveness (Issue #156).
-/

namespace Percolator.Verify.AbstractIncClaimWitness
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto Percolator
open Percolator.IncentivesModule Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.AbstractIncClaimLayout
open Percolator.Verify.AbstractIncClaimFrame Percolator.Verify.AbstractIncClaimTrace
open Percolator.Verify.AbstractIncClaimStory Percolator.Verify.AbstractCpiWitnessKit

def wProg : Pubkey := ⟨4369, 0, 0, 0⟩
def wCfgKey : Pubkey := ⟨8197, 0, 0, 0⟩
def wAuthKey : Pubkey := ⟨4500585867866943620, 17429684433323531533, 13929857618175798871, 8437743438892061585⟩
def wTgtUnd : Pubkey := ⟨12291, 0, 0, 0⟩
def wTgtKey : Pubkey := ⟨11545391494940895658, 1455597240701186274, 3101388273005338989, 18441652427868983737⟩
def wPoolKey : Pubkey := ⟨546552255030810707, 10230075417705403983, 3593666993457704688, 3790229413939059310⟩
def wRecA : Pubkey := ⟨16387, 0, 0, 0⟩
def wChkA : Pubkey := ⟨671351008030806851, 7766339289659235901, 3688271754618667108, 2793117827139962824⟩
def wRecB : Pubkey := ⟨16393, 0, 0, 0⟩
def wChkB : Pubkey := ⟨3863006560359824358, 11245913722329635965, 17042656660858242275, 4514860806658303410⟩
def wRecProg : Pubkey := ⟨0x5001, 0, 0, 0⟩
def wOwnerA : Pubkey := ⟨13189549630638545623, 4181421597044657109, 2676166062905680142, 1896305677284541103⟩
def wOwnerB : Pubkey := ⟨6523820202207428669, 13582323546524923794, 10130500117139855516, 893670041354358208⟩
def wMintKey : Pubkey := ⟨0x7001, 0, 0, 0⟩
def wDestA : Pubkey := ⟨0x8001, 0, 0, 0⟩
def wDestB : Pubkey := ⟨0x8002, 0, 0, 0⟩
def wCfg : IncPoolCfg := ⟨wProg, wCfgKey, wTgtKey, wPoolKey, wMintKey, wAuthKey, 0, 255⟩

private def putB (b : ByteArray) (off : Nat) : List UInt8 → ByteArray
  | [] => b
  | x :: xs => putB (if h : off < b.size then b.set off x h else b) (off + 1) xs
private def mkBuf (sz : Nat) (ps : List (Nat × List UInt8)) : ByteArray :=
  ps.foldl (fun b (off, xs) => putB b off xs) (ByteArray.mk (Array.replicate sz 0))

def wCfgData : ByteArray := mkBuf 208 [(0, u32ToLeBytes INC_CFG_MAGIC), (5, [255]),
  (8, pubkeyToBytes wMintKey), (104, u64ToLeBytes 100), (120, u64ToLeBytes 1000),
  (128, u64ToLeBytes 10), (136, u64ToLeBytes 100), (160, u64ToLeBytes BPS_DEN)]
def wTgtData : ByteArray := mkBuf 144 [(0, u32ToLeBytes INC_TARGET_MAGIC), (8, pubkeyToBytes wCfgKey),
  (40, pubkeyToBytes wTgtUnd), (72, pubkeyToBytes wRecProg), (104, u64ToLeBytes BPS_DEN)]
def wEmptyPoolData : ByteArray := mkBuf 104 []
def wPoolData (totalScore : UInt64) : ByteArray := mkBuf 104 [(0, u32ToLeBytes INC_POOL_MAGIC),
  (8, pubkeyToBytes wCfgKey), (48, u64ToLeBytes 100), (56, u64ToLeBytes totalScore), (72, pubkeyToBytes wTgtKey)]
def wEmptyChkData : ByteArray := mkBuf 160 []
def wChkData (recKey ownerKey : Pubkey) (score : UInt64) : ByteArray := mkBuf 160
  [(0, u32ToLeBytes INC_CHK_MAGIC), (8, pubkeyToBytes wCfgKey), (40, pubkeyToBytes wTgtKey),
   (72, pubkeyToBytes recKey), (104, pubkeyToBytes ownerKey), (144, u64ToLeBytes 110), (152, u64ToLeBytes score)]
def wRecData (owner : Pubkey) (shares : UInt64) : ByteArray := mkBuf 152 [(0, u32ToLeBytes VAULT_RECEIPT_MAGIC),
  (8, pubkeyToBytes wTgtUnd), (40, pubkeyToBytes owner), (72, u64ToLeBytes shares), (104, u64ToLeBytes 100)]
def wMintData : ByteArray := mkBuf 82 [(0, u32ToLeBytes 1), (4, pubkeyToBytes wAuthKey), (45, [1])]
def wTokData (owner : Pubkey) : ByteArray :=
  mkBuf 165 [(0, pubkeyToBytes wMintKey), (32, pubkeyToBytes owner), (108, [1])]

private def wAcctList (pData chkAData chkBData : ByteArray) : List ChainAcct :=
  [⟨wCfgKey, wProg, 1, wCfgData, false⟩, ⟨wTgtKey, wProg, 1, wTgtData, false⟩,
   ⟨wPoolKey, wProg, 1, pData, false⟩, ⟨wChkA, wProg, 1, chkAData, false⟩,
   ⟨wChkB, wProg, 1, chkBData, false⟩, ⟨wRecA, wRecProg, 1, wRecData wOwnerA 100, false⟩,
   ⟨wRecB, wRecProg, 1, wRecData wOwnerB 200, false⟩, ⟨wMintKey, splTokenProgId, 1, wMintData, false⟩,
   ⟨wDestA, splTokenProgId, 1, wTokData wOwnerA, false⟩, ⟨wDestB, splTokenProgId, 1, wTokData wOwnerB, false⟩]

def mkWChain (slot : UInt64) (pData chkAData chkBData : ByteArray) : Chain :=
  { accts := fun k => (wAcctList pData chkAData chkBData).find? (fun a => pkEqb a.key k),
    slot, epochStartTimestamp := 0, epoch := 0, leaderScheduleEpoch := 0, unixTimestamp := 0, rent := {},
    keysConsistent := fun k _ h => pkEqb_eq (@List.find?_some ChainAcct (fun x => pkEqb x.key k) _ _ h) }

def wCInit : Chain := mkWChain 100 wEmptyPoolData wEmptyChkData wEmptyChkData
def wC0 : Chain := mkWChain 100 (wPoolData 0) wEmptyChkData wEmptyChkData
def wC0S : Chain := mkWChain 110 (wPoolData 0) wEmptyChkData wEmptyChkData
def wC1 : Chain := mkWChain 110 (wPoolData 100) (wChkData wRecA wOwnerA 100) wEmptyChkData
def wC2 : Chain := mkWChain 110 (wPoolData 300) (wChkData wRecA wOwnerA 100) (wChkData wRecB wOwnerB 200)
def wC3 : Chain := mkWChain 115 (wPoolData 300) (wChkData wRecA wOwnerA 100) (wChkData wRecB wOwnerB 200)
def initPoolMetas : List TxAccMeta := mkMetas [(wCfgKey, false), (wTgtKey, false), (wPoolKey, true)]
def initPoolIx : ByteArray := ByteArray.mk #[1, 0, 0, 0, 0, 0, 0, 0, 0]
def subMetas (chkKey recKey ownerKey : Pubkey) : List TxAccMeta :=
  mkMetas [(wCfgKey, false), (wTgtKey, false), (wPoolKey, true), (chkKey, true), (recKey, false), (ownerKey, false)]
def subIx : ByteArray := ByteArray.mk #[2, 0]

theorem wCfg_wellFormed : wCfg.WellFormed := ⟨by decide, by decide, by decide +kernel, ⟨255, by decide +kernel⟩⟩
theorem wOwners_onCurve : wOwnerA ≠ wOwnerB ∧ ¬ ConcreteIsOffCurvePda wOwnerA ∧ ¬ ConcreteIsOffCurvePda wOwnerB :=
  ⟨by decide,
    by unfold ConcreteIsOffCurvePda
       decide +kernel,
    by unfold ConcreteIsOffCurvePda
       decide +kernel⟩

theorem wBirth : IncPoolBirth wCfg wC0 := by
  refine ⟨wCfg_wellFormed, by decide, by decide,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ?_, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  · intro k ⟨⟨a, ha, hOwn, hSz, _⟩, _, _, _⟩
    have hK := (pkEqb_eq (@List.find?_some ChainAcct (fun x => pkEqb x.key k) _ _ ha)).symm
    have hM := List.mem_of_find?_eq_some ha
    simp only [wAcctList, List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hK | exact absurd hSz (by decide +kernel) | exact absurd hOwn (by decide)
  · intro k ⟨a, ha, hOwn, hSz, hMag, _, _, _⟩
    have hM := List.mem_of_find?_eq_some ha
    simp only [wAcctList, List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact absurd hSz (by decide +kernel) | exact absurd hMag (by decide +kernel) |
      exact absurd hOwn (by decide)

private theorem find_cons_congr {α : Type} (p : α → Bool) {x y : α} {xs ys : List α}
    (hp : p x = p y) (hv : x = y ∨ p x = false) (ht : xs.find? p = ys.find? p) :
    (x :: xs).find? p = (y :: ys).find? p := by
  simp only [List.find?, ← hp]
  rcases hv with rfl | hf
  · simp [ht]
  · simp [hf, ht]

private theorem wAccts_eq_outside (slot : UInt64) (pD1 pD2 cAD1 cAD2 cBD1 cBD2 : ByteArray) (k : Pubkey)
    (hp : pD1 = pD2 ∨ k ≠ wPoolKey) (ha : cAD1 = cAD2 ∨ k ≠ wChkA) (hb : cBD1 = cBD2 ∨ k ≠ wChkB) :
    (mkWChain slot pD1 cAD1 cBD1).accts k = (mkWChain slot pD2 cAD2 cBD2).accts k := by
  let p : ChainAcct → Bool := fun a => pkEqb a.key k
  have mk (x : Pubkey) {d1 d2 : ByteArray} (h : d1 = d2 ∨ k ≠ x) :
      (⟨x, wProg, 1, d1, false⟩ : ChainAcct) = ⟨x, wProg, 1, d2, false⟩ ∨ p ⟨x, wProg, 1, d1, false⟩ = false :=
    h.elim (fun e => Or.inl (e ▸ rfl)) fun ne => Or.inr (Bool.eq_false_iff.mpr fun ht => ne (pkEqb_eq ht).symm)
  exact find_cons_congr p rfl (Or.inl rfl) (find_cons_congr p rfl (Or.inl rfl)
    (find_cons_congr p rfl (mk wPoolKey hp) (find_cons_congr p rfl (mk wChkA ha)
      (find_cons_congr p rfl (mk wChkB hb) rfl))))

theorem wInitPoolExec :
    ∃ sPostInit,
      handleInitEpochPool ACC_MEM_LO (serializeTx wCInit initPoolMetas [] initPoolIx wProg) = .ok () sPostInit ∧
      IncentivesModule.dispatch ACC_MEM_LO (serializeTx wCInit initPoolMetas [] initPoolIx wProg) =
        .ok () sPostInit ∧
      commitTx wCInit initPoolMetas [] sPostInit = wC0 ∧
      IncPoolBirth wCfg (commitTx wCInit initPoolMetas [] sPostInit) := by
  obtain ⟨sPost, hH, hChk⟩ := checkedResult_ok (by decide +kernel : checkedResult (handleInitEpochPool ACC_MEM_LO
    (serializeTx wCInit initPoolMetas [] initPoolIx wProg))
    (fun t => commitCheck wCInit initPoolMetas [] t.mem wC0 [wPoolKey] = true) = true)
  have hv := serializeTx_valid_input_of_bounds wCInit initPoolMetas [] initPoolIx wProg
    (agaveTxBounds_of_slot_sizes (by decide) (by decide) (by decide +kernel))
  have hDisp : IncentivesModule.dispatch ACC_MEM_LO (serializeTx wCInit initPoolMetas [] initPoolIx wProg) =
      .ok () sPost := by
    unfold IncentivesModule.dispatch
    exact (bind_ok_iff ..).mpr ⟨_, _, hv.parseIxOnly_valid, (bind_ok_iff ..).mpr ⟨(), _,
      (require_ok_iff ..).mpr ⟨by decide, rfl⟩,
      (bind_ok_iff ..).mpr ⟨1, _, (loadU8_ok_iff ..).mpr ⟨by decide +kernel, rfl⟩, hH⟩⟩⟩
  have hEq : commitTx wCInit initPoolMetas [] sPost = wC0 :=
    commitTx_eq_of_commitCheck hChk (fun k hk => wAccts_eq_outside 100 wEmptyPoolData (wPoolData 0)
      wEmptyChkData wEmptyChkData wEmptyChkData wEmptyChkData k (Or.inr fun h => by
        subst h
        simp [metaIsWritable, initPoolMetas, mkMetas] at hk) (Or.inl rfl) (Or.inl rfl))
      (by simp only [wCInit, wC0, mkWChain]) (by simp only [wCInit, wC0, mkWChain])
      (by simp only [wCInit, wC0, mkWChain]) (by simp only [wCInit, wC0, mkWChain])
      (by simp only [wCInit, wC0, mkWChain]) (by simp only [wCInit, wC0, mkWChain])
  exact ⟨sPost, hH, hDisp, hEq, hEq ▸ wBirth⟩

private theorem wSubStep {slot : UInt64} {p1 p2 a1 a2 b1 b2 : ByteArray} (chkK recK ownerK : Pubkey)
    (hSz : ∀ m ∈ subMetas chkK recK ownerK, ((mkWChain slot p1 a1 b1).acctOrEmpty m.key).data.size ≤
      MAX_PERMITTED_DATA_LENGTH)
    (hChk : checkedResult (IncentivesModule.dispatch ACC_MEM_LO
      (serializeTx (mkWChain slot p1 a1 b1) (subMetas chkK recK ownerK) [ownerK] subIx wProg))
      (fun t => commitCheck (mkWChain slot p1 a1 b1) (subMetas chkK recK ownerK) [ownerK] t.mem
        (mkWChain slot p2 a2 b2) [wPoolKey, chkK] = true) = true)
    (hClean : ∀ k, k ≠ wPoolKey → k ≠ chkK →
      (mkWChain slot p1 a1 b1).accts k = (mkWChain slot p2 a2 b2).accts k) :
    IncPoolStep wCfg (mkWChain slot p1 a1 b1) (mkWChain slot p2 a2 b2) := by
  obtain ⟨sPost, hDisp, hC⟩ := checkedResult_ok hChk
  have hEq := commitTx_eq_of_commitCheck hC (fun k hk => hClean k
    (fun h => absurd (h ▸ hk) (by simp [metaIsWritable, subMetas, mkMetas]))
    (fun h => absurd (h ▸ hk) (by simp [metaIsWritable, subMetas, mkMetas]))) rfl rfl rfl rfl rfl rfl
  exact hEq ▸ IncPoolStep.incDispatch (subMetas chkK recK ownerK) [ownerK] subIx sPost
    (agaveTxBounds_of_slot_sizes (by simp [subMetas, mkMetas, MAX_TX_ACCOUNTS]) (by decide) hSz) hDisp

theorem wStep1 : IncPoolStep wCfg wC0S wC1 :=
  wSubStep wChkA wRecA wOwnerA (by decide +kernel) (by decide +kernel) fun k hp ha => wAccts_eq_outside 110
    (wPoolData 0) (wPoolData 100) wEmptyChkData (wChkData wRecA wOwnerA 100) wEmptyChkData wEmptyChkData
    k (Or.inr hp) (Or.inr ha) (Or.inl rfl)

theorem wStep2 : IncPoolStep wCfg wC1 wC2 :=
  wSubStep wChkB wRecB wOwnerB (by decide +kernel) (by decide +kernel) fun k hp hb => wAccts_eq_outside 110
    (wPoolData 100) (wPoolData 300) (wChkData wRecA wOwnerA 100) (wChkData wRecA wOwnerA 100) wEmptyChkData
    (wChkData wRecB wOwnerB 200) k (Or.inr hp) (Or.inl rfl) (Or.inr hb)

theorem wTrace3 : IncPoolTrace wCfg wC0 wC3 :=
  IncPoolTrace.step (IncPoolTrace.step (IncPoolTrace.step (IncPoolTrace.step (IncPoolTrace.refl wC0)
    (IncPoolStep.slotTick 110 (by decide))) wStep1) wStep2) (IncPoolStep.slotTick 115 (by decide))

/-- **Concrete Kernel-Verified Non-Vacuity Witness (Issue #156)**: two-LP `InitEpochPool`,
    two `SubmitReceipt`s, and two `ClaimEpoch` steps with canonical `tryFindPda` mint authority. -/
theorem inc_two_lp_claim_liveness_witness :
    (∃ sPostInit,
      handleInitEpochPool ACC_MEM_LO (serializeTx wCInit initPoolMetas [] initPoolIx wCfg.incProg) =
        .ok () sPostInit ∧
      IncentivesModule.dispatch ACC_MEM_LO (serializeTx wCInit initPoolMetas [] initPoolIx wCfg.incProg) =
        .ok () sPostInit ∧
      commitTx wCInit initPoolMetas [] sPostInit = wC0 ∧
      IncPoolBirth wCfg (commitTx wCInit initPoolMetas [] sPostInit)) ∧
    wOwnerA ≠ wOwnerB ∧ ¬ ConcreteIsOffCurvePda wOwnerA ∧ ¬ ConcreteIsOffCurvePda wOwnerB ∧
    splTokenOwner wC3 wDestA = wOwnerA ∧ splTokenOwner wC3 wDestB = wOwnerB ∧
    IncPoolBirth wCfg wC0 ∧ IncPoolTrace wCfg wC0 wC3 ∧
    (chkRecord wC3 wChkA).epochScore.toNat = 100 ∧ (chkRecord wC3 wChkB).epochScore.toNat = 200 ∧
    (poolRecord wC3 wPoolKey).totalScore.toNat = 300 ∧ (poolRecord wC3 wPoolKey).epochMintCap.toNat = 100 ∧
    let metasA := claimMetas wCfg wChkA wOwnerA wDestA
    let metasB := claimMetas wCfg wChkB wOwnerB wDestB
    ∃ sPostA,
      handleClaimEpoch ACC_MEM_LO (serializeTx wC3 metasA [wOwnerA] claimIx wCfg.incProg) = .ok () sPostA ∧
      IncentivesModule.dispatch ACC_MEM_LO (serializeTx wC3 metasA [wOwnerA] claimIx wCfg.incProg) = .ok () sPostA ∧
      let cA := commitTx wC3 metasA [wOwnerA] sPostA
      IncPoolTrace wCfg wC0 cA ∧ (chkRecord cA wChkA).hasClaimed = 1 ∧ (splTokenAmount cA wDestA).toNat = 33 ∧
      ∃ sPostB,
        handleClaimEpoch ACC_MEM_LO (serializeTx cA metasB [wOwnerB] claimIx wCfg.incProg) = .ok () sPostB ∧
        IncentivesModule.dispatch ACC_MEM_LO (serializeTx cA metasB [wOwnerB] claimIx wCfg.incProg) = .ok () sPostB ∧
        let cB := commitTx cA metasB [wOwnerB] sPostB
        IncPoolTrace wCfg wC0 cB ∧ (chkRecord cB wChkB).hasClaimed = 1 ∧
        (poolRecord cB wPoolKey).totalMinted.toNat = 99 ∧ (splMintSupply cB wMintKey).toNat = 99 ∧
        (splTokenAmount cB wDestB).toNat = 66 := by
  have hDestOwnA : splTokenOwner wC3 wDestA = wOwnerA := by decide +kernel
  have hDestOwnB : splTokenOwner wC3 wDestB = wOwnerB := by decide +kernel
  have hDA : ClaimKeysDistinct wCfg wChkA wOwnerA wDestA := by
    unfold ClaimKeysDistinct
    decide
  have hDB : ClaimKeysDistinct wCfg wChkB wOwnerB wDestB := by
    unfold ClaimKeysDistinct
    decide
  have ⟨hUA, hUB, hSA, hSB, hTot, hCap, hM0, hSup0, hDA0, hDB0, hOpen⟩ :
      (chkRecord wC3 wChkA).hasClaimed = 0 ∧ (chkRecord wC3 wChkB).hasClaimed = 0 ∧
      (chkRecord wC3 wChkA).epochScore.toNat = 100 ∧ (chkRecord wC3 wChkB).epochScore.toNat = 200 ∧
      (poolRecord wC3 wPoolKey).totalScore.toNat = 300 ∧ (poolRecord wC3 wPoolKey).epochMintCap.toNat = 100 ∧
      (poolRecord wC3 wPoolKey).totalMinted.toNat = 0 ∧ (splMintSupply wC3 wMintKey).toNat = 0 ∧
      (splTokenAmount wC3 wDestA).toNat = 0 ∧ (splTokenAmount wC3 wDestB).toNat = 0 ∧
      cfgClaimOpenSlot wCfg wC3 = 115 :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hPoolK : wCfg.poolKey = wPoolKey := rfl
  have hMintK : wCfg.mintKey = wMintKey := rfl
  obtain ⟨hOwnerNe, hOnA, hOnB⟩ := wOwners_onCurve
  obtain ⟨_, _, _, _, _, sPostA, hHA, hDispA, hTrA, hPayA, hChkA, hDstA,
      sPostB, hHB, hDispB, hTrB, hPayB, hChkB, hMintedB, _, hSupB, hDstB⟩ :=
    inc_two_lp_claim_liveness_story wBirth wTrace3 (by decide) hOwnerNe
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel⟩
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel⟩
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
      hDestOwnA hDestOwnB hDA hDB (by decide) ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
      ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
      (by
        rw [hOpen]
        decide)
      hUA hUB (by omega) (by omega)
      (by
        rw [hPoolK]
        omega)
      (by
        rw [hMintK, hPoolK, hSup0, hSA, hSB, hCap, hTot]
        decide)
      (by
        rw [hPoolK, hDA0, hSA, hCap, hTot]
        decide)
      (by
        rw [hPoolK, hDB0, hSB, hCap, hTot]
        decide)
  rw [hPoolK] at hPayA hPayB hDstA hMintedB hSupB hDstB
  rw [hMintK] at hSupB
  have hPA33 : (UInt64.ofNat ((chkRecord wC3 wChkA).epochScore.toNat *
      (poolRecord wC3 wPoolKey).epochMintCap.toNat / (poolRecord wC3 wPoolKey).totalScore.toNat)).toNat = 33 := by
    rw [hPayA, hSA, hCap, hTot]
  have hPB66 : (UInt64.ofNat ((chkRecord wC3 wChkB).epochScore.toNat *
      (poolRecord wC3 wPoolKey).epochMintCap.toNat / (poolRecord wC3 wPoolKey).totalScore.toNat)).toNat = 66 := by
    rw [hPayB, hSB, hCap, hTot]
  exact ⟨wInitPoolExec, hOwnerNe, hOnA, hOnB, hDestOwnA, hDestOwnB, wBirth, wTrace3,
    hSA, hSB, hTot, hCap, sPostA, hHA, hDispA, hTrA, hChkA ▸ rfl, by rw [hDstA, hDA0, hPA33],
    sPostB, hHB, hDispB, hTrB, hChkB ▸ rfl, by rw [hMintedB, hM0, hPA33, hPB66],
    by rw [hSupB, hSup0, hPA33, hPB66], by rw [hDstB, hDB0, hPB66]⟩

end Percolator.Verify.AbstractIncClaimWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncClaimWitness."
