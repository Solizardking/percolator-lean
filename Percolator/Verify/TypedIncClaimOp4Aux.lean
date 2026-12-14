import Percolator.Verify.TypedIncClaimOp1Pres
import Percolator.Verify.TypedIncClaimCpiBack

/-!
# Shared `WritesOnly` Lifting Helpers for Governance/Cleanup Opcodes

Provides generic `SpanValid`, `spansDisjoint`, header-preservation, and non-104/non-160
`IncPoolLedgerInv` preservation helpers reused across Ops 4, 7, and 8.
-/

namespace Percolator.Verify.TypedIncClaimOp4Aux

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedGovernanceSpecs
open Percolator.Verify.TypedIncentivesSpecs
open Percolator.Verify.TypedIncClaimLayout
open Percolator.Verify.TypedIncClaimFrame
open Percolator.Verify.TypedIncClaimCpiBack
open Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedIncClaimOp5Pres
open Percolator.Verify.TypedIncClaimOp1Pres

theorem cfgLive_of_same {cfg : IncPoolCfg} {c c' : Chain}
    (hCfg : IncCfgLive cfg c)
    (hSome : (c.accts cfg.cfgKey).isSome = true → (c'.accts cfg.cfgKey).isSome = true)
    (hOwn : (c'.acctOrEmpty cfg.cfgKey).owner = (c.acctOrEmpty cfg.cfgKey).owner)
    (hData : (c'.acctOrEmpty cfg.cfgKey).data = (c.acctOrEmpty cfg.cfgKey).data) :
    IncCfgLive cfg c' ∧ cfgClaimOpenSlot cfg c' = cfgClaimOpenSlot cfg c ∧
    (cfgRecord c' cfg.cfgKey).terminalEpochMint = (cfgRecord c cfg.cfgKey).terminalEpochMint := by
  have hRec : cfgRecord c' cfg.cfgKey = cfgRecord c cfg.cfgKey := by
    unfold cfgRecord
    rw [hData]
  refine ⟨{
    exists_ := hSome hCfg.exists_
    ownerProg := hOwn.trans hCfg.ownerProg
    size := (congrArg ByteArray.size hData).trans hCfg.size
    magic := hRec ▸ hCfg.magic
    bump := hRec ▸ hCfg.bump
    mint := hRec ▸ hCfg.mint
    epochLenGe2 := hRec ▸ hCfg.epochLenGe2
    claimOpenFit := by
      unfold cfgClaimOpenSlot
      rw [hRec]
      exact hCfg.claimOpenFit
  }, by
    unfold cfgClaimOpenSlot
    rw [hRec], by rw [hRec]⟩

theorem slot_spanValid {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {k : Nat} (hk : k < metas.length)
    (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false)
    {sz : UInt64} (hSz : (c.acctOrEmpty (metas[k]'hk).key).data.size = sz.toNat) :
    SpanValid (AccountView.dataPtr (incSlotOf c metas sg k)) sz := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hk hndk
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hLo : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg k).toNat := hInfo.1
  have hHi : (incSlotOf c metas sg k).toNat + 88 +
      (c.acctOrEmpty (metas[k]'hk).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo.2.1
  have hPD := dataPtr_toNat_of_lt (a := incSlotOf c metas sg k) (by omega)
  exact ⟨by omega, by omega⟩

theorem slot_spansDisjoint {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {szi szj : UInt64} (hSi : (c.acctOrEmpty (metas[i]'hi).key).data.size = szi.toNat)
    (hSj : (c.acctOrEmpty (metas[j]'hj).key).data.size = szj.toNat) :
    spansDisjoint (AccountView.dataPtr (incSlotOf c metas sg i)) szi
      (AccountView.dataPtr (incSlotOf c metas sg j)) szj := by
  have hInfoI := serializeTx_slot_info c metas sg ix pid hB hi hndi
  have hInfoJ := serializeTx_slot_info c metas sg ix pid hB hj hndj
  have hHiI : (incSlotOf c metas sg i).toNat + 88 +
      (c.acctOrEmpty (metas[i]'hi).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoI.2.1
  have hHiJ : (incSlotOf c metas sg j).toNat + 88 +
      (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoJ.2.1
  have hPDI := dataPtr_toNat_of_lt (a := incSlotOf c metas sg i) (by omega)
  have hPDJ := dataPtr_toNat_of_lt (a := incSlotOf c metas sg j) (by omega)
  have hD : (incSlotOf c metas sg i).toNat + 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size +
      ABI.maxPermittedDataIncrease.toNat ≤ (incSlotOf c metas sg j).toNat ∨
    (incSlotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat ≤ (incSlotOf c metas sg i).toNat :=
    serializeTx_nonDup_disj_slots c metas sg ix pid hB hi hj hne hndi hndj
  unfold spansDisjoint
  rw [hPDI, hPDJ]
  rcases hD with h | h
  · left
    omega
  · right
    omega

theorem slot_inSpan_disj_body {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {sz : UInt64} (hSi : sz.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size + ABI.maxPermittedDataIncrease.toNat)
    {x : Ptr} (hx : SlotBody (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x) :
    ¬ inSpan (AccountView.dataPtr (incSlotOf c metas sg i)) sz x := by
  intro hIn
  have hInfoI := serializeTx_slot_info c metas sg ix pid hB hi hndi
  have hHiI : (incSlotOf c metas sg i).toNat + 88 +
      (c.acctOrEmpty (metas[i]'hi).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoI.2.1
  have hPDI := dataPtr_toNat_of_lt (a := incSlotOf c metas sg i) (by omega)
  unfold inSpan at hIn
  rw [hPDI] at hIn
  have hFullJ : inSlotFull (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
    unfold inSlotFull inSpanNat
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    all_goals omega
  unfold incSlotOf at hIn
  exact inSlotFull_disjoint_of_ne c metas sg ix pid hB hi hj hne hndi hndj hFullJ ⟨by omega, by omega⟩

theorem slot_inSpan_disj_hdr {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {m i : Nat} (hm : m < metas.length) (hi : i < metas.length)
    (hndm : ((txAccSpecs c metas sg)[m]'((txAccSpecs_length c metas sg).symm ▸ hm)).isDup = false)
    (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false)
    {w : UInt64} (hw : w.toNat ≤ (c.acctOrEmpty (metas[m]'hm).key).data.size + ABI.maxPermittedDataIncrease.toNat)
    {x : Ptr} (hx : (((incSlotOf c metas sg i).toNat + 40 ≤ x.toNat ∧
        x.toNat < (incSlotOf c metas sg i).toNat + 72) ∨
      ((incSlotOf c metas sg i).toNat + 80 ≤ x.toNat ∧
        x.toNat < (incSlotOf c metas sg i).toNat + 88))) :
    ¬ inSpan (AccountView.dataPtr (incSlotOf c metas sg m)) w x := by
  intro hIn
  have hInfoM := serializeTx_slot_info c metas sg ix pid hB hm hndm
  have hHiM : (incSlotOf c metas sg m).toNat + 88 +
      (c.acctOrEmpty (metas[m]'hm).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoM.2.1
  have hPDM := dataPtr_toNat_of_lt (a := incSlotOf c metas sg m) (by omega)
  unfold inSpan at hIn
  rw [hPDM] at hIn
  by_cases hEq : m = i
  · subst hEq
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    all_goals omega
  · have hFullI : inSlotFull (incSlotOf c metas sg i) (c.acctOrEmpty (metas[i]'hi).key).data.size x := by
      unfold inSlotFull inSpanNat
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      all_goals omega
    unfold incSlotOf at hIn
    exact inSlotFull_disjoint_of_ne c metas sg ix pid hB hm hi hEq hndm hndi hFullI ⟨by omega, by omega⟩

theorem slot_sz_of_dataLen {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {k : Nat} (hk : k < metas.length)
    (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false)
    {sz : UInt64}
    (hLen : (serializeTx c metas sg ix pid).readU64 (incSlotOf c metas sg k + ABI.accDataLenOffset) = sz) :
    (c.acctOrEmpty (metas[k]'hk).key).data.size = sz.toNat := by
  have hInfo := serializeTx_slot_info c metas sg ix pid hB hk hndk
  have hN := congrArg UInt64.toNat (hInfo.2.2.2.2.2.2.1.symm.trans hLen)
  have hU : UInt64.size = 2 ^ 64 := rfl
  rw [UInt64.toNat_ofNat_of_lt' (by
    have := hInfo.2.1
    omega)] at hN
  exact hN

theorem acct_hdr_of_mem_agree {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState} (hB : AgaveTxBounds c metas sg ix)
    {i : Nat} (hi : i < metas.length)
    (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false)
    (hHdr : ∀ x, (((incSlotOf c metas sg i).toNat + 40 ≤ x.toNat ∧
          x.toNat < (incSlotOf c metas sg i).toNat + 72) ∨
        ((incSlotOf c metas sg i).toNat + 80 ≤ x.toNat ∧
          x.toNat < (incSlotOf c metas sg i).toNat + 88)) →
      sPost.mem x = (serializeTx c metas sg ix pid).mem x) :
    ((commitTx c metas sg sPost).acctOrEmpty (metas[i]'hi).key).owner =
      (c.acctOrEmpty (metas[i]'hi).key).owner ∧
    ((commitTx c metas sg sPost).acctOrEmpty (metas[i]'hi).key).data.size =
      (c.acctOrEmpty (metas[i]'hi).key).data.size := by
  by_cases hW : metaIsWritable metas (metas[i]'hi).key = true
  · have hCommit := commitTx_writable_at_slot c metas sg sPost hW hi rfl hndi
    have hInfoI := serializeTx_slot_info c metas sg ix pid hB hi hndi
    have hHiI : (incSlotOf c metas sg i).toNat + 88 +
        (c.acctOrEmpty (metas[i]'hi).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoI.2.1
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hOA : (incSlotOf c metas sg i + ABI.accOwnerOffset).toNat = (incSlotOf c metas sg i).toNat + 40 :=
      u64_add_toNat_noWrap (by omega)
    have hLA : (incSlotOf c metas sg i + ABI.accDataLenOffset).toNat = (incSlotOf c metas sg i).toNat + 80 :=
      u64_add_toNat_noWrap (by omega)
    simp only [Chain.acctOrEmpty, hCommit]
    refine ⟨(readPubkey_eq_of_memEqRange (a := incSlotOf c metas sg i + ABI.accOwnerOffset) (by omega)
      fun x ⟨hx1, hx2⟩ => hHdr x (Or.inl ⟨by omega, by omega⟩)).trans hInfoI.2.2.2.2.1, ?_⟩
    have hU : UInt64.size = 2 ^ 64 := rfl
    rw [readChainAcctFromSlot_size,
      (readU64_eq_of_memEqRange (a := incSlotOf c metas sg i + ABI.accDataLenOffset) (by omega)
        fun x ⟨hx1, hx2⟩ => hHdr x (Or.inr ⟨by omega, by omega⟩)).trans hInfoI.2.2.2.2.2.2.1,
      UInt64.toNat_ofNat_of_lt' (by omega)]
    rfl
  · have hEq := commitTx_not_writable_eq c metas sg sPost (k := (metas[i]'hi).key) (Bool.eq_false_iff.mpr hW)
    simp [Chain.acctOrEmpty, hEq]

theorem inv_of_nonPoolChk_dirty {cfg : IncPoolCfg} {keys : List Pubkey} {cs : List Nat}
    {c c' : Chain} (inv : IncPoolLedgerInv cfg keys cs c) (hSlot : c.slot.toNat ≤ c'.slot.toNat)
    (hCfgOk : IncCfgLive cfg c' ∧ cfgClaimOpenSlot cfg c' = cfgClaimOpenSlot cfg c ∧
      (cfgRecord c' cfg.cfgKey).terminalEpochMint = (cfgRecord c cfg.cfgKey).terminalEpochMint)
    (dirty : Pubkey → Prop)
    (hDirtySz : ∀ k, dirty k →
      (c.acctOrEmpty k).data.size ≠ 104 ∧ (c.acctOrEmpty k).data.size ≠ 160 ∧
      (c'.acctOrEmpty k).data.size ≠ 104 ∧ (c'.acctOrEmpty k).data.size ≠ 160)
    (hClean : ∀ k, ¬ dirty k →
      ((c.accts k).isSome = true → (c'.accts k).isSome = true) ∧
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) :
    IncPoolLedgerInv cfg keys cs c' := by
  have hPoolClean : ¬ dirty cfg.poolKey := fun hd => (hDirtySz cfg.poolKey hd).1 inv.poolLive.size
  have hPoolSame := hClean cfg.poolKey hPoolClean
  refine inv_of_unchanged_incProg inv hSlot hCfgOk
    ⟨hPoolSame.1 inv.poolLive.exists_, hPoolSame.2.1, hPoolSame.2.2⟩
    (fun k hk => by
      by_cases hd : dirty k
      · obtain ⟨⟨a, ha, _, hSza, _⟩, _, _, _⟩ := hk
        have hEq : c'.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, ha]
        exact ((hDirtySz k hd).2.2.1 (hEq ▸ hSza)).elim
      · have hS := hClean k hd
        exact (isLivePoolFor_iff_of_same hS.1 hS.2.1 hS.2.2).mp hk)
    (fun k => by
      by_cases hd : dirty k
      · constructor
        · intro ⟨a, ha, _, hSza, _, _, _, _⟩
          have hEq : c'.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, ha]
          exact ((hDirtySz k hd).2.2.2 (hEq ▸ hSza)).elim
        · intro ⟨a, ha, _, hSza, _, _, _, _⟩
          have hEq : c.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, ha]
          exact ((hDirtySz k hd).2.1 (hEq ▸ hSza)).elim
      · have hS := hClean k hd
        exact isLiveChkFor_iff_of_same hS.1 hS.2.1 hS.2.2)
    (fun k hk => by
      have hNotD : ¬ dirty k := fun hd => by
        obtain ⟨a, ha, _, hSza, _, _, _, _⟩ := inv.chks.sound k hk
        have hEq : c.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, ha]
        exact (hDirtySz k hd).2.1 (hEq ▸ hSza)
      exact (hClean k hNotD).2.2)

end Percolator.Verify.TypedIncClaimOp4Aux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimOp4Aux."
