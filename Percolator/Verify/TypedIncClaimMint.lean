import Percolator.Verify.TypedIncClaimPre
import Percolator.Verify.TypedIncMintRun
import Percolator.Verify.TypedIncMintCpi
import LeanSVM.Verify.TypedCpiExt

/-! # Constructive SPL Token `MintTo` CPI Execution Inside `ClaimEpoch` (Op 3) -/

namespace Percolator.Verify.TypedIncClaimMint

open LeanSVM LeanSVM.CPI LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.IncentivesModule Percolator.Verify.TypedGovUnlockLayout
open Percolator.Verify.TypedGovUnlockPrims Percolator.Verify.TypedGovExecHelp
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.TypedIncSubmitRun
open Percolator.Verify.TypedIncSubmitPda Percolator.Verify.TypedIncClaimCore
open Percolator.Verify.TypedIncClaimPre Percolator.Verify.TypedIncMintCpiH
open Percolator.Verify.TypedIncMintRun Percolator.Verify.TypedIncMintCpi

private theorem mem_eq_slot {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {sMid : SvmState} {i1 i2 j : Fin k}
    (h1 : b.nonDup i1 = true) (h2 : b.nonDup i2 = true) (hj : b.nonDup j = true)
    (hNe1 : j ≠ i1) (hNe2 : j ≠ i2)
    {w1 w2 : UInt64} (hw1 : w1.toNat ≤ (b.acct i1).data.size) (hw2 : w2.toNat ≤ (b.acct i2).data.size)
    (hFr : MemStackOr b.sPre sMid (fun x => inSpan (b.dataPtr i1.val) w1 x ∨ inSpan (b.dataPtr i2.val) w2 x))
    {p n : UInt64} (hp : WithinSlot b j p n) :
    ∀ x, inSpan p n x → sMid.mem x = b.sPre.mem x := fun x hx => by
  apply hFr x
  intro hBad
  rcases hBad with hLt | hIn
  · have hLo := (b.slot_info hj).1
    have hSt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    unfold WithinSlot at hp
    unfold inSpan at hx
    omega
  · rcases hIn with hIn1 | hIn2
    · have hD := slots_disjoint hp
        (slot_data_span (b := b) (i := i1) h1 (w := w1) (Nat.le_trans hw1 (Nat.le_add_right _ _))) hNe1 hj h1
      unfold inSpan at hx hIn1
      rcases hD with hL | hR
      · omega
      · omega
    · have hD := slots_disjoint hp
        (slot_data_span (b := b) (i := i2) h2 (w := w2) (Nat.le_trans hw2 (Nat.le_add_right _ _))) hNe2 hj h2
      unfold inSpan at hx hIn2
      rcases hD with hL | hR
      · omega
      · omega

private theorem claim_slot_bounds {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k) {j : Fin k} (hj : b.nonDup j = true)
    {w : Nat} (hw : w ≤ 88 + (b.acct j).data.size) :
    ACC_MEM_LO.toNat ≤ (b.slotPtr j.val).toNat ∧ (b.slotPtr j.val).toNat + w < 2 ^ 64 :=
  ⟨(b.slot_info hj).1, by
    have hI := b.slot_info hj
    omega⟩

private theorem hdr_within {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k) {j : Fin k} {w : UInt64}
    (hw : w.toNat ≤ 88 + (b.acct j).data.size) : WithinSlot b j (b.slotPtr j.val) w := by
  unfold WithinSlot slotSize
  omega

private theorem slot_hdr_mid {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k) {sMid : SvmState} {j : Fin k}
    (hj : b.nonDup j = true) (hEq88 : ∀ x, inSpan (b.slotPtr j.val) 88 x → sMid.mem x = b.sPre.mem x) :
    accKey sMid (b.slotPtr j.val) = b.key j ∧
    accOwner sMid (b.slotPtr j.val) = (b.acct j).owner ∧
    sMid.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct j).data.size := by
  have hI := b.slot_info hj
  have hB := claim_slot_bounds b hj (w := 88) (Nat.le_add_right _ _)
  have hL : (88 : UInt64).toNat = 88 ∧ (32 : UInt64).toNat = 32 ∧ (8 : UInt64).toNat = 8 ∧
      ABI.accKeyOffset.toNat = 8 ∧ ABI.accOwnerOffset.toNat = 40 ∧ ABI.accDataLenOffset.toNat = 80 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hK8 : (AccountView.keyPtr (b.slotPtr j.val)).toNat = (b.slotPtr j.val).toNat + 8 :=
    u64_add_toNat_noWrap (by omega)
  have hO40 : (AccountView.ownerPtr (b.slotPtr j.val)).toNat = (b.slotPtr j.val).toNat + 40 :=
    u64_add_toNat_noWrap (by omega)
  have hL80 : (b.slotPtr j.val + ABI.accDataLenOffset).toNat = (b.slotPtr j.val).toNat + 80 :=
    u64_add_toNat_noWrap (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [accKey, readPubkey_eq_of_memEqRange (s2 := b.sPre) (by omega) fun x hx =>
      hEq88 x (by
        unfold inSpan at hx ⊢
        omega)]
    exact hI.2.2.2.1
  · rw [accOwner, readPubkey_eq_of_memEqRange (s2 := b.sPre) (by omega) fun x hx =>
      hEq88 x (by
        unfold inSpan at hx ⊢
        omega)]
    exact hI.2.2.2.2.1
  · rw [readU64_eq_of_memEqRange (s2 := b.sPre) (by omega) fun x hx =>
      hEq88 x (by
        unfold inSpan at hx ⊢
        omega)]
    exact hI.2.2.2.2.2.2.1

theorem claim_mint_exec_bundle {cfg : IncCfg} {poolKey chkKey ownerKey destTokKey : Pubkey}
    {c : Chain} {payout : UInt64} {sMid : SvmState}
    (b : TxSlotBundle c (claimMetas cfg.cfgKey poolKey chkKey ownerKey cfg.mintKey destTokKey
      cfg.incAuthKey splTokenProgId) [ownerKey] claimIx cfg.incProg 8)
    (nd : ∀ i : Fin 8, b.nonDup i = true)
    (h : ClaimPre cfg poolKey chkKey ownerKey destTokKey c payout)
    (hFrMid : MemStackOr b.sPre sMid (fun x => inSpan (b.dataPtr 1) EpochPool.size x ∨
      inSpan (b.dataPtr 2) ReceiptCheckpoint.size x))
    (hPoolMid : EpochPool.read sMid (b.dataPtr 1) =
      { incPoolRecord c poolKey with totalMinted := (incPoolRecord c poolKey).totalMinted + payout })
    (hSpLo : 369 ≤ sMid.stackSp.toNat) (hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hHand : sMid.cpiHandler = defaultCpiHandler)
    (hBase : sMid.cpiBaselineMem = none) (hAlloc : sMid.txDataAllocated = 0)
    (hLink : sMid.linkedCalleeProgs = []) (hCid : sMid.callerProgramId = pubkeyToBytes cfg.incProg)
    (hPriv : sMid.callerSlotPrivileges = b.sPre.callerSlotPrivileges) :
    ∃ sPost,
      CPI.tokenMintToSigned (b.slotPtr 7) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
        payout TAG_INC_MINT (AccountView.keyPtr (b.slotPtr 0)) cfg.bump sMid = .ok () sPost ∧
      sPost.readU64 (b.dataPtr 4 + 36) = splMintSupply c cfg.mintKey + payout ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtyDataSlots [1, 2, 4, 5] x →
        sPost.mem x = b.sPre.mem x) ∧
      EpochPool.read sPost (b.dataPtr 1) =
        { incPoolRecord c poolKey with totalMinted := (incPoolRecord c poolKey).totalMinted + payout } := by
  let metas := claimMetas cfg.cfgKey poolKey chkKey ownerKey cfg.mintKey destTokKey cfg.incAuthKey splTokenProgId
  have hLits : (82 : UInt64).toNat = 82 ∧ (165 : UInt64).toNat = 165 ∧ (4 : UInt64).toNat = 4 ∧
      (8 : UInt64).toNat = 8 ∧ (32 : UInt64).toNat = 32 ∧ (36 : UInt64).toNat = 36 ∧
      (45 : UInt64).toNat = 45 ∧ (64 : UInt64).toNat = 64 ∧ (108 : UInt64).toNat = 108 ∧
      (0 : UInt64).toNat = 0 ∧ (88 : UInt64).toNat = 88 ∧ (170 : UInt64).toNat = 170 ∧
      (253 : UInt64).toNat = 253 ∧ ABI.accDataOffset.toNat = 88 ∧ ABI.accKeyOffset.toNat = 8 ∧
      EpochPool.size.toNat = 104 ∧ ReceiptCheckpoint.size.toNat = 160 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hS1 : (b.acct 1).data.size = 104 := h.poolLive.size
  have hS2 : (b.acct 2).data.size = 160 := h.chkLive.size
  have hS4 : (b.acct 4).data.size = 82 := h.cfgLive.mintSize
  have hS5 : (b.acct 5).data.size = 165 := h.destSz
  have hMemEq : ∀ (j : Fin 8), j ≠ 1 → j ≠ 2 → ∀ (p n : UInt64), WithinSlot b j p n →
      ∀ x, inSpan p n x → sMid.mem x = b.sPre.mem x :=
    fun j hj1 hj2 p n hp => mem_eq_slot b (nd 1) (nd 2) (nd j) hj1 hj2 (by omega) (by omega) hFrMid hp
  have hH0 := slot_hdr_mid b (nd 0) (hMemEq 0 (by decide) (by decide) _ 88 (hdr_within b (by omega)))
  have hH4 := slot_hdr_mid b (nd 4) (hMemEq 4 (by decide) (by decide) _ 88 (hdr_within b (by omega)))
  have hH5 := slot_hdr_mid b (nd 5) (hMemEq 5 (by decide) (by decide) _ 88 (hdr_within b (by omega)))
  have hH6 := slot_hdr_mid b (nd 6) (hMemEq 6 (by decide) (by decide) _ 88 (hdr_within b (by omega)))
  have hH7 := slot_hdr_mid b (nd 7) (hMemEq 7 (by decide) (by decide) _ 88 (hdr_within b (by omega)))
  have hTokB : ACC_MEM_LO.toNat ≤ (b.slotPtr 7).toNat ∧ (b.slotPtr 7).toNat + 88 < 2 ^ 64 :=
    claim_slot_bounds b (nd 7) (w := 88) (by omega)
  have hMintB : ACC_MEM_LO.toNat ≤ (b.slotPtr 4).toNat ∧ (b.slotPtr 4).toNat + 170 < 2 ^ 64 :=
    claim_slot_bounds b (nd 4) (w := 170) (by omega)
  have hDstB : ACC_MEM_LO.toNat ≤ (b.slotPtr 5).toNat ∧ (b.slotPtr 5).toNat + 253 < 2 ^ 64 :=
    claim_slot_bounds b (nd 5) (w := 253) (by omega)
  have hAuthB : ACC_MEM_LO.toNat ≤ (b.slotPtr 6).toNat ∧ (b.slotPtr 6).toNat + 88 < 2 ^ 64 :=
    claim_slot_bounds b (nd 6) (w := 88) (by omega)
  have hSeedB : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr 0)).toNat ∧
      (AccountView.keyPtr (b.slotPtr 0)).toNat + 32 < 2 ^ 64 := by
    have h0B : ACC_MEM_LO.toNat ≤ (b.slotPtr 0).toNat ∧ (b.slotPtr 0).toNat + 88 < 2 ^ 64 :=
      claim_slot_bounds b (nd 0) (w := 88) (by omega)
    have hK8 : (AccountView.keyPtr (b.slotPtr 0)).toNat = (b.slotPtr 0).toNat + 8 := u64_add_toNat_noWrap (by omega)
    omega
  have hDisjMD : spansDisjoint (b.slotPtr 4) 170 (b.slotPtr 5) 253 :=
    slots_disjoint (hdr_within b (j := 4) (by omega)) (hdr_within b (j := 5) (by omega)) (by decide) (nd 4) (nd 5)
  have hEqM := hMemEq 4 (by decide) (by decide) (b.dataPtr 4) 82
    (slot_data_span (b := b) (i := 4) (nd 4) (w := 82) (by omega))
  have hEqD := hMemEq 5 (by decide) (by decide) (b.dataPtr 5) 165
    (slot_data_span (b := b) (i := 5) (nd 5) (w := 165) (by omega))
  have hDp4 : (b.dataPtr 4).toNat = (b.slotPtr 4).toNat + 88 := u64_add_toNat_noWrap (by omega)
  have hDp5 : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 := u64_add_toNat_noWrap (by omega)
  have hMi : sMid.readU32 (b.dataPtr 4) = 1 := by
    rw [readU32_eq_of_memEqRange (s2 := b.sPre) (by omega) fun x hx =>
      hEqM x (by
        unfold inSpan at hx ⊢
        omega)]
    have hP := pre_u32_eq b (i := 4) (nd 4) (off := 0) (by omega)
    rw [u64_add_0] at hP
    exact hP.symm.trans h.cfgLive.mintAuthSome
  have hMa : readPubkey sMid (b.dataPtr 4 + 4) = accKey sMid (b.slotPtr 6) := by
    have h4 : (b.dataPtr 4 + 4).toNat = (b.dataPtr 4).toNat + 4 := u64_add_toNat_noWrap (by omega)
    rw [readPubkey_eq_of_memEqRange (s2 := b.sPre) (by omega) fun x hx =>
      hEqM x (by
        unfold inSpan at hx ⊢
        omega), show accKey sMid (b.slotPtr 6) = cfg.incAuthKey from hH6.1]
    exact (pre_pubkey_eq b (i := 4) (nd 4) (off := 4) (by omega)).symm.trans h.cfgLive.mintAuth
  have hMInit : sMid.mem (b.dataPtr 4 + 45) = 1 := by
    have h45 : (b.dataPtr 4 + 45).toNat = (b.dataPtr 4).toNat + 45 := u64_add_toNat_noWrap (by omega)
    rw [hEqM _ (by
      unfold inSpan
      omega)]
    exact (pre_u8_eq b (i := 4) (nd 4) (off := 45) (by omega)).symm.trans h.cfgLive.mintInit
  have hDm : readPubkey sMid (b.dataPtr 5) = accKey sMid (b.slotPtr 4) := by
    rw [readPubkey_eq_of_memEqRange (s2 := b.sPre) (by omega) fun x hx =>
      hEqD x (by
        unfold inSpan at hx ⊢
        omega), show accKey sMid (b.slotPtr 4) = cfg.mintKey from hH4.1]
    have hP := pre_pubkey_eq b (i := 5) (nd 5) (off := 0) (by omega)
    rw [u64_add_0] at hP
    exact hP.symm.trans h.destMint
  have hDInit : sMid.mem (b.dataPtr 5 + 108) = 1 := by
    have h108 : (b.dataPtr 5 + 108).toNat = (b.dataPtr 5).toNat + 108 := u64_add_toNat_noWrap (by omega)
    rw [hEqD _ (by
      unfold inSpan
      omega)]
    exact (pre_u8_eq b (i := 5) (nd 5) (off := 108) (by omega)).symm.trans h.destState
  have hSupMid : sMid.readU64 (b.dataPtr 4 + 36) = splMintSupply c cfg.mintKey := by
    have h36 : (b.dataPtr 4 + 36).toNat = (b.dataPtr 4).toNat + 36 := u64_add_toNat_noWrap (by omega)
    rw [readU64_eq_of_memEqRange (s2 := b.sPre) (by omega) fun x hx =>
      hEqM x (by
        unfold inSpan at hx ⊢
        omega)]
    exact (pre_u64_eq b (i := 4) (nd 4) (off := 36) (by omega)).symm
  have hDstMid : sMid.readU64 (b.dataPtr 5 + 64) = byteArrayReadU64 (c.acctOrEmpty destTokKey).data 64 := by
    have h64 : (b.dataPtr 5 + 64).toNat = (b.dataPtr 5).toNat + 64 := u64_add_toNat_noWrap (by omega)
    rw [readU64_eq_of_memEqRange (s2 := b.sPre) (by omega) fun x hx =>
      hEqD x (by
        unfold inSpan at hx ⊢
        omega)]
    exact (pre_u64_eq b (i := 5) (nd 5) (off := 64) (by omega)).symm
  have hPM : b.sPre.callerSlotPrivileges (b.slotPtr 4 + ABI.accLamportsOffset) =
      some (decide (cfg.mintKey ∈ [ownerKey]), metaIsWritable metas cfg.mintKey) :=
    b.bundle_callerSlotPrivileges_at (i := 4) (nd 4)
  have hPD : b.sPre.callerSlotPrivileges (b.slotPtr 5 + ABI.accLamportsOffset) =
      some (decide (destTokKey ∈ [ownerKey]), metaIsWritable metas destTokKey) :=
    b.bundle_callerSlotPrivileges_at (i := 5) (nd 5)
  have hPA : b.sPre.callerSlotPrivileges (b.slotPtr 6 + ABI.accLamportsOffset) =
      some (decide (cfg.incAuthKey ∈ [ownerKey]), metaIsWritable metas cfg.incAuthKey) :=
    b.bundle_callerSlotPrivileges_at (i := 6) (nd 6)
  have hW4 : metaIsWritable metas cfg.mintKey = true := by simp [metas, claimMetas, mkMetas, metaIsWritable]
  have hW5 : metaIsWritable metas destTokKey = true := by simp [metas, claimMetas, mkMetas, metaIsWritable]
  have hN := h.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at hN
  have hK4 : accKey sMid (b.slotPtr 4) = cfg.mintKey := hH4.1
  have hK5 : accKey sMid (b.slotPtr 5) = destTokKey := hH5.1
  have hK6 : accKey sMid (b.slotPtr 6) = cfg.incAuthKey := hH6.1
  have hK0 : readPubkey sMid (AccountView.keyPtr (b.slotPtr 0)) = cfg.cfgKey := hH0.1
  obtain ⟨sPost, hMintOk⟩ := tokenMintToSigned_exec_ok hHand hBase hAlloc hLink
    (by
      rw [hCid]
      simp [pubkeyToBytes, u64ToLeBytes]) hSpLo hSpHi
    hTokB.1 hTokB.2 hH7.1 hMintB.1 hMintB.2 hDstB.1 hDstB.2 hAuthB.1 hAuthB.2 hSeedB.1 hSeedB.2
    hDisjMD (hH4.2.1.trans h.cfgLive.mintOwner) (hH5.2.1.trans h.destOwn)
    (hH4.2.2.trans (congrArg UInt64.ofNat h.cfgLive.mintSize))
    (hH5.2.2.trans (congrArg UInt64.ofNat h.destSz))
    (by simp [accCallerWritable, hPriv, hPM, hW4]) (by simp [accCallerWritable, hPriv, hPD, hW5])
    hMi hMa hMInit hDm hDInit (hSupMid ▸ h.mintSupFit) (hDstMid ▸ h.destAmtFit)
    (by simp [hPriv, hPM]) (by simp [hPriv, hPD]) (by simp [hPriv, hPA])
    (fun hEq => hN.2.2.2.2.1.1 (hK4.symm.trans (hEq.trans hK5)))
    (fun hEq => hN.2.2.2.2.1.2.1 (hK4.symm.trans (hEq.trans hK6)))
    (fun hEq => hN.2.2.2.2.2.1.1 (hK5.symm.trans (hEq.trans hK6)))
    (by
      rw [hCid, hK6, hK0]
      exact h.authDer)
    (hK6.symm ▸ h.authOff)
  have hMintSpec := tokenMintToSigned_ok hHand (by omega) hSpHi hTokB.1 hTokB.2 hH7.1
    hMintB.1 hMintB.2 hDstB.1 hDstB.2 hAuthB.1 hAuthB.2 hSeedB.1 hSeedB.2 hDisjMD hMintOk
  refine ⟨sPost, hMintOk, ?_, ?_, ?_⟩
  · change sPost.readU64 (AccountView.dataPtr (b.slotPtr 4) + 36) = _
    rw [hMintSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact congrArg (· + payout) hSupMid
  · intro x hLo hNotD
    have hSt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hNotMint : ¬ SplMintToFootprint (b.slotPtr 4) (b.slotPtr 5) x := fun hF => hNotD (hF.elim
      (fun h4 => ⟨4, by decide, nd 4, dirty_inSlot b (i := 4) (nd 4) (off := 36) (w := 8) (by omega) h4⟩)
      (fun h5 => ⟨5, by decide, nd 5, dirty_inSlot b (i := 5) (nd 5) (off := 64) (w := 8) (by omega) h5⟩))
    rw [hMintSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hLo hNotMint]
    exact hFrMid x fun hBad => hBad.elim (fun hLt => by omega) fun hIn => hNotD (hIn.elim
      (fun h1 => ⟨1, by decide, nd 1, dirty_inSlot b (i := 1) (nd 1) (off := 0) (w := EpochPool.size)
        (by omega) (by simpa [u64_add_0] using h1)⟩)
      (fun h2 => ⟨2, by decide, nd 2, dirty_inSlot b (i := 2) (nd 2) (off := 0) (w := ReceiptCheckpoint.size)
        (by omega) (by simpa [u64_add_0] using h2)⟩))
  · rw [← hPoolMid]
    have hSp1 := dataPtr_spanValid b (i := 1) (nd 1) (sz := EpochPool.size) h.poolLive.size
    refine EpochPool.read_congr hSp1 fun x hx => hMintSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x
      (by
        have h1B : ACC_MEM_LO.toNat ≤ (b.slotPtr 1).toNat ∧ (b.slotPtr 1).toNat + 88 < 2 ^ 64 :=
          claim_slot_bounds b (nd 1) (w := 88) (by omega)
        have hDp1 : (b.dataPtr 1).toNat = (b.slotPtr 1).toNat + 88 := u64_add_toNat_noWrap (by omega)
        unfold inSpan at hx
        omega)
      (fun hF => hF.elim (fun h4 => by
        have hD : spansDisjoint (b.dataPtr 1) EpochPool.size (b.dataPtr 4) 82 := slots_disjoint
          (slot_data_span (b := b) (i := 1) (nd 1) (w := EpochPool.size) (by omega))
          (slot_data_span (b := b) (i := 4) (nd 4) (w := 82) (by omega)) (by decide) (nd 1) (nd 4)
        have h36 : (b.dataPtr 4 + 36).toNat = (b.dataPtr 4).toNat + 36 := u64_add_toNat_noWrap (by omega)
        change inSpan (b.dataPtr 4 + 36) 8 x at h4
        unfold inSpan at hx h4
        unfold spansDisjoint at hD
        omega) (fun h5 => by
        have hD : spansDisjoint (b.dataPtr 1) EpochPool.size (b.dataPtr 5) 165 := slots_disjoint
          (slot_data_span (b := b) (i := 1) (nd 1) (w := EpochPool.size) (by omega))
          (slot_data_span (b := b) (i := 5) (nd 5) (w := 165) (by omega)) (by decide) (nd 1) (nd 5)
        have h64 : (b.dataPtr 5 + 64).toNat = (b.dataPtr 5).toNat + 64 := u64_add_toNat_noWrap (by omega)
        change inSpan (b.dataPtr 5 + 64) 8 x at h5
        unfold inSpan at hx h5
        unfold spansDisjoint at hD
        omega))

end Percolator.Verify.TypedIncClaimMint

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimMint."
