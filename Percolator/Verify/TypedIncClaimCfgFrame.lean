import Percolator.Verify.TypedIncClaimOp4Aux

/-!
# Shared Frame Helpers for Config-Tail & Non-Pool/Checkpoint Slot Writes

Provides `cfgLive_of_prefix160_agree`, `wspan_field_miss`, `cfg_prefix160_ok_of_mem`,
`slot_miss_data`, and `inv_of_cfg160_and_dirty_slots`, reused by Op 4 (`ApplyGovProposal`)
and Op 8 (`VetoPendingActivation`).
-/

namespace Percolator.Verify.TypedIncClaimCfgFrame

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedGovernanceSpecs
open Percolator.Verify.TypedIncentivesSpecs
open Percolator.Verify.TypedIncClaimLayout
open Percolator.Verify.TypedIncClaimFrame
open Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedIncClaimOp5Pres
open Percolator.Verify.TypedIncClaimOp4Aux

theorem cfgLive_of_prefix160_agree {cfg : IncPoolCfg} {c c' : Chain}
    (hCfg : IncCfgLive cfg c)
    (hEx : (c'.accts cfg.cfgKey).isSome = true)
    (hOwn : (c'.acctOrEmpty cfg.cfgKey).owner = cfg.incProg)
    (hSz : (c'.acctOrEmpty cfg.cfgKey).data.size = IncentiveConfig.size.toNat)
    (hPre : ∀ i, i < 160 →
      byteArrayRead (c'.acctOrEmpty cfg.cfgKey).data i =
        byteArrayRead (c.acctOrEmpty cfg.cfgKey).data i) :
    IncCfgLive cfg c' ∧ cfgClaimOpenSlot cfg c' = cfgClaimOpenSlot cfg c ∧
    (cfgRecord c' cfg.cfgKey).terminalEpochMint = (cfgRecord c cfg.cfgKey).terminalEpochMint := by
  have hU32 : ∀ off, off + 4 ≤ 160 →
      byteArrayReadU32 (c'.acctOrEmpty cfg.cfgKey).data off =
        byteArrayReadU32 (c.acctOrEmpty cfg.cfgKey).data off := fun off hoff => by
    unfold byteArrayReadU32
    rw [hPre off (by omega), hPre (off + 1) (by omega), hPre (off + 2) (by omega), hPre (off + 3) (by omega)]
  have hU64 : ∀ off, off + 8 ≤ 160 →
      byteArrayReadU64 (c'.acctOrEmpty cfg.cfgKey).data off =
        byteArrayReadU64 (c.acctOrEmpty cfg.cfgKey).data off := fun off hoff => by
    unfold byteArrayReadU64
    rw [hU32 off (by omega), hU32 (off + 4) (by omega)]
  have hPk : ∀ off, off + 32 ≤ 160 →
      byteArrayReadPubkey (c'.acctOrEmpty cfg.cfgKey).data off =
        byteArrayReadPubkey (c.acctOrEmpty cfg.cfgKey).data off := fun off hoff => by
    unfold byteArrayReadPubkey
    rw [hU64 off (by omega), hU64 (off + 8) (by omega), hU64 (off + 16) (by omega), hU64 (off + 24) (by omega)]
  have hMag : (cfgRecord c' cfg.cfgKey).magic = (cfgRecord c cfg.cfgKey).magic := hU32 0 (by decide)
  have hBump : (cfgRecord c' cfg.cfgKey).pdaBump = (cfgRecord c cfg.cfgKey).pdaBump := hPre 5 (by decide)
  have hMint : (cfgRecord c' cfg.cfgKey).mint = (cfgRecord c cfg.cfgKey).mint := hPk 8 (by decide)
  have hTerm : (cfgRecord c' cfg.cfgKey).terminalEpochMint = (cfgRecord c cfg.cfgKey).terminalEpochMint :=
    hU64 120 (by decide)
  have hLen : (cfgRecord c' cfg.cfgKey).epochLenSlots = (cfgRecord c cfg.cfgKey).epochLenSlots :=
    hU64 128 (by decide)
  have hGen : (cfgRecord c' cfg.cfgKey).genesisSlot = (cfgRecord c cfg.cfgKey).genesisSlot :=
    hU64 136 (by decide)
  have hCO : cfgClaimOpenSlot cfg c' = cfgClaimOpenSlot cfg c := by
    unfold cfgClaimOpenSlot
    rw [hGen, hLen]
  refine ⟨⟨hEx, hOwn, hSz, hMag.trans hCfg.magic, hMint.trans hCfg.mint, hBump.trans hCfg.bump,
    hLen ▸ hCfg.epochLenGe2, hCO ▸ hCfg.claimOpenFit⟩, hCO, hTerm⟩

theorem wspan_field_miss {base : Ptr} {sz : Nat} {off : UInt64} {w : Nat} {x : Ptr}
    (hHi : base.toNat + sz < 2 ^ 64) (hFit : off.toNat + w ≤ sz)
    (hNot : ¬ (base.toNat + off.toNat ≤ x.toNat ∧ x.toNat < base.toNat + off.toNat + w)) :
    ¬ SymExec.WSpan (base + off) w x := by
  intro hW
  have hAdd : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  unfold SymExec.WSpan at hW
  rw [hAdd] at hW
  have hxlt := x.toNat_lt
  by_cases hGe : base.toNat + off.toNat ≤ x.toNat
  · have h1 : x.toNat + (2 ^ 64 - (base.toNat + off.toNat)) =
        2 ^ 64 + (x.toNat - (base.toNat + off.toNat)) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hW
    exact hNot ⟨hGe, by omega⟩
  · rw [Nat.mod_eq_of_lt (by omega)] at hW
    omega

theorem wspan_sub {base : Ptr} {lo hi sz : Nat} {off : UInt64} {w : Nat} {x : Ptr}
    (hHi : base.toNat + sz < 2 ^ 64) (hLo : lo ≤ off.toNat) (hEnd : off.toNat + w ≤ hi) (hHiSz : hi ≤ sz)
    (hNot : ¬ (base.toNat + lo ≤ x.toNat ∧ x.toNat < base.toNat + hi)) :
    ¬ SymExec.WSpan (base + off) w x :=
  wspan_field_miss hHi (by omega) fun ⟨h1, h2⟩ => hNot ⟨by omega, by omega⟩

theorem wspan_sub0 {base : Ptr} {sz : Nat} {off : UInt64} {w : Nat} {x : Ptr}
    (hHi : base.toNat + sz < 2 ^ 64) (hEnd : off.toNat + w ≤ sz)
    (hNot : ¬ (base.toNat ≤ x.toNat ∧ x.toNat < base.toNat + sz)) :
    ¬ SymExec.WSpan (base + off) w x :=
  wspan_field_miss hHi hEnd fun ⟨h1, h2⟩ => hNot ⟨by omega, by omega⟩

theorem cfg_prefix160_ok_of_mem {cfg : IncPoolCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState} (hB : AgaveTxBounds c metas sg ix)
    (hCfg : IncCfgLive cfg c) (h0lt : 0 < metas.length) (hC0 : cfg.cfgKey = (metas[0]'h0lt).key)
    (hnd0 : ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isDup = false)
    (hHdr0 : ((commitTx c metas sg sPost).acctOrEmpty (metas[0]'h0lt).key).owner =
        (c.acctOrEmpty (metas[0]'h0lt).key).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty (metas[0]'h0lt).key).data.size =
        (c.acctOrEmpty (metas[0]'h0lt).key).data.size)
    (hPre160 : ∀ x, (AccountView.dataPtr (incSlotOf c metas sg 0)).toNat ≤ x.toNat →
        x.toNat < (AccountView.dataPtr (incSlotOf c metas sg 0)).toNat + 160 →
        sPost.mem x = (serializeTx c metas sg ix cfg.incProg).mem x) :
    IncCfgLive cfg (commitTx c metas sg sPost) ∧
    cfgClaimOpenSlot cfg (commitTx c metas sg sPost) = cfgClaimOpenSlot cfg c ∧
    (cfgRecord (commitTx c metas sg sPost) cfg.cfgKey).terminalEpochMint =
      (cfgRecord c cfg.cfgKey).terminalEpochMint := by
  by_cases hW : metaIsWritable metas cfg.cfgKey = true
  · have hCommit := commitTx_writable_at_slot c metas sg sPost hW h0lt hC0.symm hnd0
    have hInfo0 := serializeTx_slot_info c metas sg ix cfg.incProg hB h0lt hnd0
    have hHi0 : (incSlotOf c metas sg 0).toNat + 88 +
        (c.acctOrEmpty (metas[0]'h0lt).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo0.2.1
    have hPD0 := dataPtr_toNat_of_lt (a := incSlotOf c metas sg 0) (by omega)
    have hSzC : (c.acctOrEmpty (metas[0]'h0lt).key).data.size = 208 := hC0 ▸ hCfg.size
    refine cfgLive_of_prefix160_agree hCfg (by
      rw [hCommit]
      rfl) ((hC0 ▸ hHdr0.1).trans hCfg.ownerProg) ((hC0 ▸ hHdr0.2).trans hCfg.size) fun i hi => ?_
    have hPostSz : ((commitTx c metas sg sPost).acctOrEmpty cfg.cfgKey).data.size = 208 :=
      (hC0 ▸ hHdr0.2).trans hCfg.size
    simp only [Chain.acctOrEmpty, hCommit] at hPostSz ⊢
    rw [readChainAcctFromSlot_size] at hPostSz
    have hPostSz' : (sPost.readU64 (incSlotOf c metas sg 0 + ABI.accDataLenOffset)).toNat = 208 := hPostSz
    have hB1 := readChainAcctFromSlot_byte sPost cfg.cfgKey (incSlotOf c metas sg 0)
      (c.acctOrEmpty cfg.cfgKey).executable i (by omega)
    have hAdd : (AccountView.dataPtr (incSlotOf c metas sg 0) + UInt64.ofNat i).toNat =
        (AccountView.dataPtr (incSlotOf c metas sg 0)).toNat + i :=
      u64_add_ofNat_toNat_noWrap (by omega)
    have hM := hPre160 (AccountView.dataPtr (incSlotOf c metas sg 0) + UInt64.ofNat i) (by omega) (by omega)
    have hB0 := hInfo0.2.2.2.2.2.2.2.2.2 i (by omega)
    exact hB1.trans (hM.trans (hC0 ▸ hB0))
  · have hEq := commitTx_not_writable_eq c metas sg sPost (k := cfg.cfgKey) (Bool.eq_false_iff.mpr hW)
    exact cfgLive_of_same hCfg (fun h => by
      rw [hEq]
      exact h) (by simp [Chain.acctOrEmpty, hEq]) (by simp [Chain.acctOrEmpty, hEq])

theorem slot_miss_data {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {m j w : Nat} (hm : m < metas.length)
    (hndm : ((txAccSpecs c metas sg)[m]'((txAccSpecs_length c metas sg).symm ▸ hm)).isDup = false)
    (hw : w ≤ (c.acctOrEmpty (metas[m]'hm).key).data.size)
    (hj : j < metas.length)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {x : Ptr}
    (hCase : (m ≠ j ∧ SlotBody (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x) ∨
      (((incSlotOf c metas sg j).toNat + 40 ≤ x.toNat ∧ x.toNat < (incSlotOf c metas sg j).toNat + 72) ∨
       ((incSlotOf c metas sg j).toNat + 80 ≤ x.toNat ∧ x.toNat < (incSlotOf c metas sg j).toNat + 88))) :
    ¬ ((AccountView.dataPtr (incSlotOf c metas sg m)).toNat ≤ x.toNat ∧
        x.toNat < (AccountView.dataPtr (incSlotOf c metas sg m)).toNat + w) := by
  intro ⟨h1, h2⟩
  have hInfoM := serializeTx_slot_info c metas sg ix pid hB hm hndm
  have hHiM : (incSlotOf c metas sg m).toNat + 88 +
      (c.acctOrEmpty (metas[m]'hm).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoM.2.1
  have hU : UInt64.size = 2 ^ 64 := rfl
  have hIn : inSpan (AccountView.dataPtr (incSlotOf c metas sg m)) (UInt64.ofNat w) x := by
    unfold inSpan
    rw [UInt64.toNat_ofNat_of_lt' (by omega)]
    exact ⟨h1, h2⟩
  have hFit : (UInt64.ofNat w).toNat ≤ (c.acctOrEmpty (metas[m]'hm).key).data.size +
      ABI.maxPermittedDataIncrease.toNat := by
    rw [UInt64.toNat_ofNat_of_lt' (by omega)]
    omega
  rcases hCase with ⟨hne, hBody⟩ | hHdr
  · exact slot_inSpan_disj_body (pid := pid) hB hm hj hne hndm hndj hFit hBody hIn
  · exact slot_inSpan_disj_hdr (pid := pid) hB hm hj hndm hndj hFit hHdr hIn

theorem inv_of_cfg160_and_dirty_slots {cfg : IncPoolCfg} {keys : List Pubkey} {cs : List Nat}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (inv : IncPoolLedgerInv cfg keys cs c)
    (h0lt : 0 < metas.length)
    (hnd0 : ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isDup = false)
    (hSz0 : (c.acctOrEmpty (metas[0]'h0lt).key).data.size = 208)
    (isDirty : Nat → Prop)
    (hDirtyInfo : ∀ m, isDirty m →
      ∃ (hm : m < metas.length),
        ((txAccSpecs c metas sg)[m]'((txAccSpecs_length c metas sg).symm ▸ hm)).isDup = false ∧
        (c.acctOrEmpty (metas[m]'hm).key).data.size ≠ 104 ∧
        (c.acctOrEmpty (metas[m]'hm).key).data.size ≠ 160 ∧
        (c.acctOrEmpty (metas[m]'hm).key).data.size ≠ 208)
    (hMem : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ ((AccountView.dataPtr (incSlotOf c metas sg 0)).toNat + 160 ≤ x.toNat ∧
          x.toNat < (AccountView.dataPtr (incSlotOf c metas sg 0)).toNat + 208) →
      (∀ m (hm : m < metas.length), isDirty m →
        ¬ ((AccountView.dataPtr (incSlotOf c metas sg m)).toNat ≤ x.toNat ∧
            x.toNat < (AccountView.dataPtr (incSlotOf c metas sg m)).toNat +
              (c.acctOrEmpty (metas[m]'hm).key).data.size)) →
      sPost.mem x = (serializeTx c metas sg ix cfg.incProg).mem x) :
    IncPoolLedgerInv cfg keys cs (commitTx c metas sg sPost) := by
  have hInfo0 := serializeTx_slot_info c metas sg ix cfg.incProg hB h0lt hnd0
  have hHi0 : (incSlotOf c metas sg 0).toNat + 88 + (c.acctOrEmpty (metas[0]'h0lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo0.2.1
  have hPD0 := dataPtr_toNat_of_lt (a := incSlotOf c metas sg 0) (by omega)
  have hHdr : ∀ (i : Nat) (hi : i < metas.length)
      (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false),
      ((commitTx c metas sg sPost).acctOrEmpty (metas[i]'hi).key).owner =
        (c.acctOrEmpty (metas[i]'hi).key).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty (metas[i]'hi).key).data.size =
        (c.acctOrEmpty (metas[i]'hi).key).data.size := fun i hi hndi =>
    acct_hdr_of_mem_agree (pid := cfg.incProg) hB hi hndi fun x hx =>
      hMem x (by
        have hLoI : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg i).toNat :=
          (serializeTx_slot_info c metas sg ix cfg.incProg hB hi hndi).1
        rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
        all_goals omega)
        (fun ⟨h1, h2⟩ => slot_miss_data (pid := cfg.incProg) hB h0lt hnd0 (by omega) hi hndi (Or.inr hx) ⟨by omega, h2⟩)
        (fun m hm hDm => by
          obtain ⟨_, hndm, -, -, -⟩ := hDirtyInfo m hDm
          exact slot_miss_data (pid := cfg.incProg) hB hm hndm (Nat.le_refl _) hi hndi (Or.inr hx))
  let dirtyKey : Pubkey → Prop := fun k =>
    k = (metas[0]'h0lt).key ∨ ∃ (m : Nat) (hm : m < metas.length), isDirty m ∧ k = (metas[m]'hm).key
  have hClean : ∀ k, ¬ dirtyKey k →
      ((c.accts k).isSome = true → ((commitTx c metas sg sPost).accts k).isSome = true) ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := fun k hNot =>
    acct_same_of_slotBody (pid := cfg.incProg) hB fun j hj hkj hndj x hx => by
      have hLoJ : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg j).toNat :=
        (serializeTx_slot_info c metas sg ix cfg.incProg hB hj hndj).1
      have h0 : 0 ≠ j := fun h => by
        subst h
        exact hNot (Or.inl hkj.symm)
      refine hMem x (by
        rcases (hkj.symm ▸ hx) with ⟨h1, _⟩ | ⟨h1, _⟩
        all_goals omega)
        (fun ⟨h1, h2⟩ => slot_miss_data (pid := cfg.incProg) hB h0lt hnd0 (by omega) hj hndj
          (Or.inl ⟨h0, hkj.symm ▸ hx⟩) ⟨by omega, h2⟩)
        (fun m hm hDm => by
          obtain ⟨_, hndm, -, -, -⟩ := hDirtyInfo m hDm
          have hne : m ≠ j := fun h => by
            subst h
            exact hNot (Or.inr ⟨m, hm, hDm, hkj.symm⟩)
          exact slot_miss_data (pid := cfg.incProg) hB hm hndm (Nat.le_refl _) hj hndj
            (Or.inl ⟨hne, hkj.symm ▸ hx⟩))
  have hCfgOk : IncCfgLive cfg (commitTx c metas sg sPost) ∧
      cfgClaimOpenSlot cfg (commitTx c metas sg sPost) = cfgClaimOpenSlot cfg c ∧
      (cfgRecord (commitTx c metas sg sPost) cfg.cfgKey).terminalEpochMint =
        (cfgRecord c cfg.cfgKey).terminalEpochMint := by
    by_cases hC0 : cfg.cfgKey = (metas[0]'h0lt).key
    · refine cfg_prefix160_ok_of_mem hB inv.cfgLive h0lt hC0 hnd0 (hHdr 0 h0lt hnd0) fun x h1 h2 =>
        hMem x (by
          have hLo0 : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg 0).toNat := hInfo0.1
          omega) (by omega) fun m hm hDm => by
            obtain ⟨_, hndm, -, -, hne208⟩ := hDirtyInfo m hDm
            have hne : m ≠ 0 := fun h => by
              subst h
              exact hne208 hSz0
            exact slot_miss_data (pid := cfg.incProg) hB hm hndm (Nat.le_refl _) h0lt hnd0
              (Or.inl ⟨hne, Or.inr ⟨by omega, by omega⟩⟩)
    · have hS := hClean cfg.cfgKey fun hD => by
        rcases hD with h0 | ⟨m, hm, hDm, hkm⟩
        · exact hC0 h0
        · obtain ⟨_, _, -, -, hne208⟩ := hDirtyInfo m hDm
          exact hne208 (hkm ▸ inv.cfgLive.size)
      exact cfgLive_of_same inv.cfgLive hS.1 hS.2.1 hS.2.2
  refine inv_of_nonPoolChk_dirty inv (Nat.le_refl _) hCfgOk dirtyKey (fun k hD => by
    rcases hD with rfl | ⟨m, hm, hDm, rfl⟩
    · have hS := (hHdr 0 h0lt hnd0).2
      rw [hS, hSz0]
      exact ⟨by decide, by decide, by decide, by decide⟩
    · obtain ⟨_, hndm, hne104, hne160, -⟩ := hDirtyInfo m hDm
      have hS := (hHdr m hm hndm).2
      rw [hS]
      exact ⟨hne104, hne160, hne104, hne160⟩) hClean

end Percolator.Verify.TypedIncClaimCfgFrame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimCfgFrame."
