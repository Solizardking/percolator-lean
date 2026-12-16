import Percolator.Verify.TypedIncDrainFrame

/-! # Prefix-160 Config Preservation Helper for Incentives Ops `4` and `8` -/

namespace Percolator.Verify.TypedIncCfgPrefix

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.AbstractIncentivesSpecs Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.AbstractGovOpTailA
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.TypedIncDrainFrame

private theorem baReadU32_eq {b1 b2 : ByteArray} {off : Nat}
    (h : ∀ k < 4, byteArrayRead b1 (off + k) = byteArrayRead b2 (off + k)) :
    byteArrayReadU32 b1 off = byteArrayReadU32 b2 off := by
  unfold byteArrayReadU32
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3]

private theorem baReadU64_eq {b1 b2 : ByteArray} {off : Nat}
    (h : ∀ k < 8, byteArrayRead b1 (off + k) = byteArrayRead b2 (off + k)) :
    byteArrayReadU64 b1 off = byteArrayReadU64 b2 off := by
  unfold byteArrayReadU64
  rw [baReadU32_eq (off := off) (fun k hk => h k (by omega)),
    baReadU32_eq (off := off + 4) (fun k hk => by
      have := h (4 + k) (by omega)
      simpa [Nat.add_assoc] using this)]

private theorem baReadPk_eq {b1 b2 : ByteArray} {off : Nat}
    (h : ∀ k < 32, byteArrayRead b1 (off + k) = byteArrayRead b2 (off + k)) :
    byteArrayReadPubkey b1 off = byteArrayReadPubkey b2 off := by
  unfold byteArrayReadPubkey
  rw [baReadU64_eq (off := off) (fun k hk => h k (by omega)),
    baReadU64_eq (off := off + 8) (fun k hk => by
      have := h (8 + k) (by omega)
      simpa [Nat.add_assoc] using this),
    baReadU64_eq (off := off + 16) (fun k hk => by
      have := h (16 + k) (by omega)
      simpa [Nat.add_assoc] using this),
    baReadU64_eq (off := off + 24) (fun k hk => by
      have := h (24 + k) (by omega)
      simpa [Nat.add_assoc] using this)]

theorem incCfgLive_of_prefix160_eq {cfg : IncCfg} {c c' : Chain}
    (hC : IncCfgLive cfg c) (hCE : (c'.accts cfg.cfgKey).isSome = true)
    (hCO : (c'.acctOrEmpty cfg.cfgKey).owner = (c.acctOrEmpty cfg.cfgKey).owner)
    (hCS : (c'.acctOrEmpty cfg.cfgKey).data.size = (c.acctOrEmpty cfg.cfgKey).data.size)
    (hP160 : ∀ k < 160,
      byteArrayRead (c'.acctOrEmpty cfg.cfgKey).data k = byteArrayRead (c.acctOrEmpty cfg.cfgKey).data k)
    (hME : (c'.accts cfg.mintKey).isSome = true)
    (hMO : (c'.acctOrEmpty cfg.mintKey).owner = (c.acctOrEmpty cfg.mintKey).owner)
    (hMD : (c'.acctOrEmpty cfg.mintKey).data = (c.acctOrEmpty cfg.mintKey).data) :
    IncCfgLive cfg c' := by
  have hU32 : ∀ off, off + 4 ≤ 160 →
      byteArrayReadU32 (c'.acctOrEmpty cfg.cfgKey).data off =
        byteArrayReadU32 (c.acctOrEmpty cfg.cfgKey).data off := fun off ho =>
    baReadU32_eq fun k hk => hP160 (off + k) (by omega)
  have hU64 : ∀ off, off + 8 ≤ 160 →
      byteArrayReadU64 (c'.acctOrEmpty cfg.cfgKey).data off =
        byteArrayReadU64 (c.acctOrEmpty cfg.cfgKey).data off := fun off ho =>
    baReadU64_eq fun k hk => hP160 (off + k) (by omega)
  have hPk : ∀ off, off + 32 ≤ 160 →
      byteArrayReadPubkey (c'.acctOrEmpty cfg.cfgKey).data off =
        byteArrayReadPubkey (c.acctOrEmpty cfg.cfgKey).data off := fun off ho =>
    baReadPk_eq fun k hk => hP160 (off + k) (by omega)
  exact {
    cfgExists := hCE
    cfgOwner := hCO.trans hC.cfgOwner
    cfgSize := hCS.trans hC.cfgSize
    cfgMagic := (hU32 0 (by decide)).trans hC.cfgMagic
    cfgBump := (hP160 5 (by decide)).trans hC.cfgBump
    cfgMint := (hPk 8 (by decide)).trans hC.cfgMint
    cfgGovProg := (hPk 40 (by decide)).trans hC.cfgGovProg
    cfgGovRealm := (hPk 72 (by decide)).trans hC.cfgGovRealm
    cfgInitMint := (hU64 104 (by decide)).trans hC.cfgInitMint
    cfgRamp := (hU64 112 (by decide)).trans hC.cfgRamp
    cfgTerminal := (hU64 120 (by decide)).trans hC.cfgTerminal
    cfgEpochLen := (hU64 128 (by decide)).trans hC.cfgEpochLen
    cfgGenesis := (hU64 136 (by decide)).trans hC.cfgGenesis
    cfgDelay := (hU64 144 (by decide)).trans hC.cfgDelay
    cfgMaxTargets := (hU64 152 (by decide)).trans hC.cfgMaxTargets
    mintExists := hME
    mintOwner := hMO.trans hC.mintOwner
    mintSize := by
      rw [hMD]
      exact hC.mintSize
    mintInit := by
      rw [hMD]
      exact hC.mintInit
    mintAuthSome := by
      rw [hMD]
      exact hC.mintAuthSome
    mintAuth := by
      rw [hMD]
      exact hC.mintAuth
  }

theorem incCfgLive_of_slot0_tail_writes {cfg : IncCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hC : IncCfgLive cfg c) (hB : AgaveTxBounds c metas sg ix)
    (h0lt : 0 < metas.length)
    (hnd0 : ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isDup = false)
    (hSz0 : (c.acctOrEmpty (metas[0]'h0lt).key).data.size = 208)
    (hM' : ((commitTx c metas sg sPost).acctOrEmpty cfg.mintKey).owner = (c.acctOrEmpty cfg.mintKey).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty cfg.mintKey).data = (c.acctOrEmpty cfg.mintKey).data)
    (hSameOther : ∀ k, (metas[0]'h0lt).key ≠ k → (c.acctOrEmpty k).data.size = 208 →
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data)
    (hS0Mem : ∀ x, (slotOf c metas sg 0).toNat + 40 ≤ x.toNat →
      x.toNat < (slotOf c metas sg 0).toNat + 248 →
      x.toNat < (slotOf c metas sg 0).toNat + 72 ∨ (slotOf c metas sg 0).toNat + 80 ≤ x.toNat →
      sPost.mem x = (serializeTx c metas sg ix cfg.incProg).mem x) :
    IncCfgLive cfg (commitTx c metas sg sPost) := by
  by_cases h0c : (metas[0]'h0lt).key = cfg.cfgKey
  · have hInfo0 := serializeTx_slot_info c metas sg ix cfg.incProg hB h0lt hnd0
    have hHi0 : (slotOf c metas sg 0).toNat + 88 + (c.acctOrEmpty (metas[0]'h0lt).key).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo0.2.1
    have hPD0 := dataPtr_toNat_of_lt (a := slotOf c metas sg 0) (by omega)
    have hOwn0 : readPubkey sPost (AccountView.ownerPtr (slotOf c metas sg 0)) =
        (c.acctOrEmpty (metas[0]'h0lt).key).owner := by
      have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
      have hP : (AccountView.ownerPtr (slotOf c metas sg 0)).toNat = (slotOf c metas sg 0).toNat + 40 := by
        rw [AccountView.ownerPtr, u64_add_toNat_noWrap (by omega), h40]
      exact (AbstractIncMintCpiH.readPk_eq_of_mem_agree (by omega) fun x hx1 hx2 =>
        hS0Mem x (by omega) (by omega) (Or.inl (by omega))).trans hInfo0.2.2.2.2.1
    have hLen0 : sPost.readU64 (slotOf c metas sg 0 + ABI.accDataLenOffset) = 208 := by
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hL : (slotOf c metas sg 0 + ABI.accDataLenOffset).toNat = (slotOf c metas sg 0).toNat + 80 := by
        rw [u64_add_toNat_noWrap (by omega), h80]
      exact (readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        exact hS0Mem x (by omega) (by omega) (Or.inr (by omega))).trans
          (hInfo0.2.2.2.2.2.2.1.trans (congrArg UInt64.ofNat hSz0))
    rcases commitTx_accts_cases c metas sg sPost cfg.cfgKey with hEq | ⟨j, hj, hkj, -, hndj, hSlot⟩
    · have hSame : (commitTx c metas sg sPost).acctOrEmpty cfg.cfgKey = c.acctOrEmpty cfg.cfgKey := by
        unfold Chain.acctOrEmpty
        rw [hEq]
      exact incCfgLive_of_same_accts hC (commitTx_isSome_of_isSome _ _ _ _ _ hC.cfgExists)
        (congrArg ChainAcct.owner hSame) (congrArg ChainAcct.data hSame)
        (commitTx_isSome_of_isSome _ _ _ _ _ hC.mintExists) hM'.1 hM'.2
    · have hj0 : j = 0 := txAccSpecs_nonDup_unique c metas sg hj h0lt hndj hnd0 (hkj.trans h0c.symm)
      subst hj0
      dsimp only [slotOf] at hOwn0 hLen0
      refine incCfgLive_of_prefix160_eq hC (commitTx_isSome_of_isSome _ _ _ _ _ hC.cfgExists)
        (by
          rw [Chain.acctOrEmpty, hSlot]
          dsimp only
          rw [readChainAcctFromSlot_owner, hOwn0, h0c])
        (by
          rw [Chain.acctOrEmpty, hSlot]
          dsimp only
          rw [readChainAcctFromSlot_size, hLen0, hC.cfgSize]
          rfl)
        (fun k hk => by
          rw [Chain.acctOrEmpty, hSlot]
          dsimp only
          have h208k : k < (sPost.readU64
              (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0 + ABI.accDataLenOffset)).toNat := by
            rw [hLen0]
            exact Nat.lt_trans hk (by decide)
          let ex0 : Bool := ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isExecutable != 0
          have hBpost := readChainAcctFromSlot_byte sPost cfg.cfgKey
            (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) ex0 k h208k
          rw [hBpost]
          have hkOff : (AccountView.dataPtr (slotOf c metas sg 0) + UInt64.ofNat k).toNat =
              (slotOf c metas sg 0).toNat + 88 + k := by
            have hkN : (UInt64.ofNat k).toNat = k := by
              rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
            rw [u64_add_toNat_noWrap (by omega), hPD0, hkN]
          have hMemEq := hS0Mem (AccountView.dataPtr (slotOf c metas sg 0) + UInt64.ofNat k)
            (by omega) (by omega) (Or.inr (by omega))
          dsimp only [slotOf] at hMemEq
          rw [hMemEq]
          have hPreB := hInfo0.2.2.2.2.2.2.2.2.2 k (by omega)
          rw [h0c] at hPreB
          exact hPreB)
        (commitTx_isSome_of_isSome _ _ _ _ _ hC.mintExists) hM'.1 hM'.2
  · have hC' := hSameOther cfg.cfgKey h0c hC.cfgSize
    exact incCfgLive_of_same_accts hC (commitTx_isSome_of_isSome _ _ _ _ _ hC.cfgExists) hC'.1 hC'.2
      (commitTx_isSome_of_isSome _ _ _ _ _ hC.mintExists) hM'.1 hM'.2

theorem inc_preserve_from_cfg_tail_writes {cfg : IncCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hC : IncCfgLive cfg c) (hPS : IncPoolsSafe cfg c) (hB : AgaveTxBounds c metas sg ix)
    (h0lt : 0 < metas.length)
    (hnd0 : ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isDup = false)
    (hSz0 : (c.acctOrEmpty (metas[0]'h0lt).key).data.size = 208)
    (hPostSz : ∀ k, ((commitTx c metas sg sPost).acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size)
    (hSameOf : ∀ k, ((c.acctOrEmpty k).data.size = 82 ∨ (c.acctOrEmpty k).data.size = 104 ∨
        (c.acctOrEmpty k).data.size = 160 ∨ ((metas[0]'h0lt).key ≠ k ∧ (c.acctOrEmpty k).data.size = 208)) →
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data)
    (hS0Mem : ∀ x, (slotOf c metas sg 0).toNat + 40 ≤ x.toNat →
      x.toNat < (slotOf c metas sg 0).toNat + 248 →
      x.toNat < (slotOf c metas sg 0).toNat + 72 ∨ (slotOf c metas sg 0).toNat + 80 ≤ x.toNat →
      sPost.mem x = (serializeTx c metas sg ix cfg.incProg).mem x) :
    let c' := commitTx c metas sg sPost
    IncCfgLive cfg c' ∧
    splMintSupply c' cfg.mintKey = splMintSupply c cfg.mintKey ∧
    IncPoolsSafe cfg c' ∧
    (∀ k, livePoolMinted cfg c' k = livePoolMinted cfg c k) ∧
    (∀ k, (c.acctOrEmpty k).data.size = 160 ∨ (c'.acctOrEmpty k).data.size = 160 →
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) ∧
    IncPoolFrozen cfg c c' := by
  have hM' := hSameOf cfg.mintKey (Or.inl hC.mintSize)
  refine ⟨incCfgLive_of_slot0_tail_writes hC hB h0lt hnd0 hSz0 hM'
      (fun k hne h208 => hSameOf k (Or.inr (Or.inr (Or.inr ⟨hne, h208⟩)))) hS0Mem, by
      unfold splMintSupply
      rw [hM'.2], fun k hL => ?_, fun k => ?_, fun k hk => ?_, fun k hL => ?_⟩
  · have h104 : (c.acctOrEmpty k).data.size = 104 := (hPostSz k).symm.trans hL.size
    have hEq := hSameOf k (Or.inr (Or.inl h104))
    have hL0 := incPoolLive_of_owner_data hL hEq.1.symm hEq.2.symm
    have hR : incPoolRecord (commitTx c metas sg sPost) k = incPoolRecord c k := by
      unfold incPoolRecord
      rw [hEq.2]
    rw [hR]
    exact hPS k hL0
  · by_cases h104 : (c.acctOrEmpty k).data.size = 104
    · have hEq := hSameOf k (Or.inr (Or.inl h104))
      have hR : incPoolRecord (commitTx c metas sg sPost) k = incPoolRecord c k := by
        unfold incPoolRecord
        rw [hEq.2]
      simp only [livePoolMinted, hEq.1, hEq.2, hR]
    · have hPre0 : livePoolMinted cfg c k = 0 := by
        simp only [livePoolMinted]
        split
        · rename_i hBad
          exact absurd hBad.2.1 h104
        · rfl
      rw [hPre0]
      simp only [livePoolMinted, hPostSz k]
      split
      · rename_i hBad
        exact absurd hBad.2.1 h104
      · rfl
  · have h160 : (c.acctOrEmpty k).data.size = 160 := by
      rcases hk with h | h
      · exact h
      · exact (hPostSz k).symm.trans h
    exact hSameOf k (Or.inr (Or.inr (Or.inl h160)))
  · have hEq := hSameOf k (Or.inr (Or.inl hL.size))
    exact incPoolFrozen_at_of_owner_data hL hEq.1 hEq.2

end Percolator.Verify.TypedIncCfgPrefix

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncCfgPrefix."
