import Percolator.Verify.TypedIncClaimMint

/-! # Constructive `ClaimEpoch` (Op 3) Execution & `commitTx` Readback -/

namespace Percolator.Verify.TypedIncSafetyClaimExists

open LeanSVM LeanSVM.CPI LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.IncentivesModule Percolator.Verify.TypedGovUnlockLayout
open Percolator.Verify.TypedGovUnlockPrims Percolator.Verify.TypedGovExecHelp
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.TypedIncSubmitRun
open Percolator.Verify.TypedIncSubmitPda Percolator.Verify.TypedIncClaimCore
open Percolator.Verify.TypedIncClaimPre Percolator.Verify.TypedIncClaimMint

private theorem header_not_dirty {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k) (nd : ∀ i : Fin k, b.nonDup i = true)
    {dirty : List Nat} {j : Fin k} {x : UInt64}
    (hx : inSpan (b.slotPtr j.val) 88 x) : ¬ b.inDirtyDataSlots dirty x := by
  intro ⟨i, _, _, hIn⟩
  by_cases hij : j = i
  · subst hij
    have hI := b.slot_info (nd j)
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have h88o : ABI.accDataOffset.toNat = 88 := rfl
    have hDp : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 := u64_add_toNat_noWrap (by omega)
    unfold inSpan at hx
    unfold inSpanNat at hIn
    omega
  · have h88 : (88 : UInt64).toNat = 88 := rfl
    have hSz64 : UInt64.size = 2 ^ 64 := rfl
    have hI := b.slot_info (nd i)
    have hWj : WithinSlot b j (b.slotPtr j.val) 88 := by
      unfold WithinSlot slotSize
      omega
    have hWTo : (UInt64.ofNat ((b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat)).toNat =
        (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat := UInt64.toNat_ofNat_of_lt (by omega)
    have hWi : WithinSlot b i (b.dataPtr i.val)
        (UInt64.ofNat ((b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat)) :=
      slot_data_span (b := b) (i := i) (nd i)
        (w := UInt64.ofNat ((b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat)) (by
          rw [hWTo]
          exact Nat.le_refl _)
    have hD := slots_disjoint hWj hWi hij (nd j) (nd i)
    unfold inSpan at hx
    unfold inSpanNat at hIn
    unfold spansDisjoint at hD
    omega

private theorem slot_hdr_post {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k) (nd : ∀ i : Fin k, b.nonDup i = true)
    {sPost : SvmState} {dirty : List Nat}
    (hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtyDataSlots dirty x → sPost.mem x = b.sPre.mem x)
    (j : Fin k) :
    accOwner sPost (b.slotPtr j.val) = (b.acct j).owner ∧
    sPost.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct j).data.size := by
  have hI := b.slot_info (nd j)
  have hEq88 : ∀ x, inSpan (b.slotPtr j.val) 88 x → sPost.mem x = b.sPre.mem x := fun x hx =>
    hFr x (by
      have := hI.1
      unfold inSpan at hx
      omega) (header_not_dirty b nd hx)
  have hL : (88 : UInt64).toNat = 88 ∧ (32 : UInt64).toNat = 32 ∧ (8 : UInt64).toNat = 8 ∧
      ABI.accOwnerOffset.toNat = 40 ∧ ABI.accDataLenOffset.toNat = 80 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hO40 : (AccountView.ownerPtr (b.slotPtr j.val)).toNat = (b.slotPtr j.val).toNat + 40 :=
    u64_add_toNat_noWrap (by omega)
  have hL80 : (b.slotPtr j.val + ABI.accDataLenOffset).toNat = (b.slotPtr j.val).toNat + 80 :=
    u64_add_toNat_noWrap (by omega)
  refine ⟨?_, ?_⟩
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

private theorem claim_of_bundle {cfg : IncCfg} {poolKey chkKey ownerKey destTokKey : Pubkey}
    {c : Chain} {payout : UInt64}
    (b : TxSlotBundle c (claimMetas cfg.cfgKey poolKey chkKey ownerKey cfg.mintKey destTokKey
      cfg.incAuthKey splTokenProgId) [ownerKey] claimIx cfg.incProg 8)
    (nd : ∀ i : Fin 8, b.nonDup i = true)
    (h : ClaimPre cfg poolKey chkKey ownerKey destTokKey c payout) :
    let metas := claimMetas cfg.cfgKey poolKey chkKey ownerKey cfg.mintKey destTokKey cfg.incAuthKey splTokenProgId
    ∃ sPost,
      handleClaimEpoch ACC_MEM_LO b.sPre = .ok () sPost ∧
      IncentivesModule.dispatch ACC_MEM_LO b.sPre = .ok () sPost ∧
      let c' := commitTx c metas [ownerKey] sPost
      IncPoolLive cfg poolKey c' ∧
      incPoolRecord c' poolKey =
        { incPoolRecord c poolKey with totalMinted := (incPoolRecord c poolKey).totalMinted + payout } ∧
      splMintSupply c' cfg.mintKey = splMintSupply c cfg.mintKey + payout ∧
      (∀ k, k ≠ poolKey → k ≠ chkKey → k ≠ cfg.mintKey → k ≠ destTokKey → c'.accts k = c.accts k) := by
  let metas := claimMetas cfg.cfgKey poolKey chkKey ownerKey cfg.mintKey destTokKey cfg.incAuthKey splTokenProgId
  obtain ⟨sMid, hPre, hFrMid, hPoolMid, hSpLo, hSpHi, hHand, hBase, hAlloc, hLink, hCid, hPriv⟩ :=
    claim_prefix_bundle b nd h
  obtain ⟨sPost, hMintOk, hSupPost, hFrPost, hPoolPost⟩ :=
    claim_mint_exec_bundle b nd h hFrMid hPoolMid hSpLo hSpHi hHand hBase hAlloc hLink hCid hPriv
  have hRun : handleClaimEpoch ACC_MEM_LO b.sPre = .ok () sPost := by
    have hEq : handleClaimEpoch ACC_MEM_LO = (do
      let (tok, mint, dest, auth, p, kp, bmp) ← claimPrefix ACC_MEM_LO
      CPI.tokenMintToSigned tok mint dest auth p TAG_INC_MINT kp bmp) := by
      funext s
      unfold handleClaimEpoch claimPrefix
      rfl
    rw [hEq]
    exact bind_step hPre hMintOk
  have hDisp : IncentivesModule.dispatch ACC_MEM_LO b.sPre = .ok () sPost := by
    have hTag : b.sPre.readU8 ((ixSlice b).ptr + 0) = 3 := by
      have h0 := readIxByte b (off := 0) (by decide)
      have hB : byteArrayRead claimIx 0 = 3 := by decide
      simpa [u64_add_0, hB] using h0
    unfold IncentivesModule.dispatch
    apply bind_step (parseIxOnly_ok b)
    apply req_step (by
      simp [ixSlice, claimIx]
      decide)
    apply bind_step (show loadU8 (ixSlice b).ptr 0 b.sPre = .ok 3 b.sPre from congrArg (SvmStep.ok · b.sPre) hTag)
    exact hRun
  have hW1 : metaIsWritable metas poolKey = true := by simp [metas, claimMetas, mkMetas, metaIsWritable]
  have hW4 : metaIsWritable metas cfg.mintKey = true := by simp [metas, claimMetas, mkMetas, metaIsWritable]
  have hHdr1 := slot_hdr_post b nd hFrPost 1
  have hHdr4 := slot_hdr_post b nd hFrPost 4
  have hLen1 : 1 < metas.length := by simp [metas, claimMetas, mkMetas]
  have hLen4 : 4 < metas.length := by simp [metas, claimMetas, mkMetas]
  have hPAcc := commitTx_writable_at_slot c metas [ownerKey] sPost hW1 hLen1 rfl (b.hNonDup 1 (nd 1))
  have hMAcc := commitTx_writable_at_slot c metas [ownerKey] sPost hW4 hLen4 rfl (b.hNonDup 4 (nd 4))
  let pNew := readChainAcctFromSlot sPost poolKey (b.slotPtr 1) (c.acctOrEmpty poolKey).executable
  let mNew := readChainAcctFromSlot sPost cfg.mintKey (b.slotPtr 4) (c.acctOrEmpty cfg.mintKey).executable
  have hPOwn' : pNew.owner = cfg.incProg := hHdr1.1.trans h.poolLive.ownerProg
  have hPSz' : pNew.data.size = 104 := by
    rw [readChainAcctFromSlot_size]
    have hL : sPost.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = 104 :=
      hHdr1.2.trans (congrArg UInt64.ofNat h.poolLive.size)
    rw [hL]
    rfl
  have hMSz' : mNew.data.size = 82 := by
    rw [readChainAcctFromSlot_size]
    have hL : sPost.readU64 (b.slotPtr 4 + ABI.accDataLenOffset) = 82 :=
      hHdr4.2.trans (congrArg UInt64.ofNat h.cfgLive.mintSize)
    rw [hL]
    rfl
  have hPRec' : EpochPool.readBytes pNew.data = EpochPool.read sPost (b.dataPtr 1) := by
    have hSp1 : SpanValid (b.dataPtr 1) EpochPool.size :=
      dataPtr_spanValid b (i := 1) (nd 1) (sz := EpochPool.size) h.poolLive.size
    let codec : TypedStructCodec EpochPool := svm_codec EpochPool
    exact codec.readBytes_eq hSp1 fun k hk => by
      have hE : codec.size.toNat = 104 := rfl
      have hSz : (readChainAcctFromSlot sPost poolKey (accPtr ACC_MEM_LO (txAccSpecs c metas [ownerKey]) 1)
          (c.acctOrEmpty poolKey).executable).data.size = 104 := hPSz'
      exact commitTx_slot_readU8 c metas [ownerKey] sPost hLen1 rfl (b.hNonDup 1 (nd 1)) hW1 hPAcc k (by omega)
  have hPRecFinal : incPoolRecord (commitTx c metas [ownerKey] sPost) poolKey =
      { incPoolRecord c poolKey with totalMinted := (incPoolRecord c poolKey).totalMinted + payout } := by
    unfold incPoolRecord Chain.acctOrEmpty
    rw [hPAcc]
    exact hPRec'.trans hPoolPost
  have hSupFinal : splMintSupply (commitTx c metas [ownerKey] sPost) cfg.mintKey =
      splMintSupply c cfg.mintKey + payout := by
    unfold splMintSupply Chain.acctOrEmpty
    rw [hMAcc]
    have hI4 := b.slot_info (nd 4)
    have h88o : ABI.accDataOffset.toNat = 88 := rfl
    have hS4 : (b.acct 4).data.size = 82 := h.cfgLive.mintSize
    have hDp4 : (b.dataPtr 4).toNat = (b.slotPtr 4).toNat + 88 := u64_add_toNat_noWrap (by
      have h4 : (b.slotPtr 4).toNat = (b.slotPtr (4 : Fin 8).val).toNat := rfl
      omega)
    have hFit : 36 + 8 ≤ mNew.data.size := by omega
    have hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas [ownerKey]) 4)).toNat + 36 + 8 ≤ 2 ^ 64 := by
      change (b.dataPtr 4).toNat + 36 + 8 ≤ 2 ^ 64
      have h4 : (b.slotPtr 4).toNat = (b.slotPtr (4 : Fin 8).val).toNat := rfl
      omega
    rw [commitTx_slot_readU64 c metas [ownerKey] sPost hLen4 rfl (b.hNonDup 4 (nd 4)) hW4 hMAcc 36 hFit hNW]
    exact hSupPost
  refine ⟨sPost, hRun, hDisp,
    ⟨by
        unfold Chain.acctOrEmpty
        rw [hPAcc]
        exact hPOwn',
      by
        unfold Chain.acctOrEmpty
        rw [hPAcc]
        exact hPSz',
      by
        rw [hPRecFinal]
        exact h.poolLive.magic,
      by
        rw [hPRecFinal]
        exact h.poolLive.cfgMatch⟩,
    hPRecFinal, hSupFinal, fun k hkp hkk hkm hkd => commitTx_readOnly_eq c metas [ownerKey] sPost (by
      unfold metaIsWritable
      simp [metas, claimMetas, mkMetas, Ne.symm hkp, Ne.symm hkk, Ne.symm hkm, Ne.symm hkd])⟩

/-- **Constructive `ClaimEpoch` (op 3)**: executes compiled `handleClaimEpoch` and
    `IncentivesModule.dispatch` over authentic `defaultCpiHandler` SPL Token `MintTo` CPI. -/
theorem inc_dispatch_claimEpoch_exists {cfg : IncCfg}
    {poolKey chkKey ownerKey destTokKey : Pubkey} {c : Chain} {payout : UInt64}
    (hOwnSz : (c.acctOrEmpty ownerKey).data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (hAuthSz : (c.acctOrEmpty cfg.incAuthKey).data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (hTokSz : (c.acctOrEmpty splTokenProgId).data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (h : ClaimPre cfg poolKey chkKey ownerKey destTokKey c payout) :
    let metas := claimMetas cfg.cfgKey poolKey chkKey ownerKey cfg.mintKey destTokKey cfg.incAuthKey splTokenProgId
    let s0 := serializeTx c metas [ownerKey] claimIx cfg.incProg
    AgaveTxBounds c metas [ownerKey] claimIx ∧
    ∃ sPost,
      handleClaimEpoch ACC_MEM_LO s0 = .ok () sPost ∧
      IncentivesModule.dispatch ACC_MEM_LO s0 = .ok () sPost ∧
      let c' := commitTx c metas [ownerKey] sPost
      IncPoolLive cfg poolKey c' ∧
      incPoolRecord c' poolKey =
        { incPoolRecord c poolKey with totalMinted := (incPoolRecord c poolKey).totalMinted + payout } ∧
      splMintSupply c' cfg.mintKey = splMintSupply c cfg.mintKey + payout ∧
      (∀ k, k ≠ poolKey → k ≠ chkKey → k ≠ cfg.mintKey → k ≠ destTokKey → c'.accts k = c.accts k) := by
  let b := mkBundle (c := c) (metas := claimMetas cfg.cfgKey poolKey chkKey ownerKey cfg.mintKey destTokKey
      cfg.incAuthKey splTokenProgId) (signers := [ownerKey]) (ix := claimIx) (pid := cfg.incProg)
    (by simpa [claimMetas, mkMetas] using h.nodup)
    (by simp [claimMetas, mkMetas, MAX_TX_ACCOUNTS])
    (by decide)
    (fun m hm => by
      simp only [claimMetas, mkMetas, List.map, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [h.cfgLive.cfgSize]
        decide
      · rw [h.poolLive.size]
        decide
      · rw [h.chkLive.size]
        decide
      · exact hOwnSz
      · rw [h.cfgLive.mintSize]
        decide
      · rw [h.destSz]
        decide
      · exact hAuthSz
      · exact hTokSz)
  exact ⟨b.hB, claim_of_bundle b (fun _ => rfl) h⟩

end Percolator.Verify.TypedIncSafetyClaimExists

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncSafetyClaimExists."
