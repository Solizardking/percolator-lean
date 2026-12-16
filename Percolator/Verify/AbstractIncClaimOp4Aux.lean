import Percolator.Verify.AbstractIncClaimOp1Pres
import Percolator.Verify.AbstractIncClaimCpiBack
import Percolator.Verify.AbstractGovToIncDefs

/-!
# Shared `WritesOnly` Lifting Helpers for Governance/Cleanup Opcodes

Provides generic `SpanValid`, `spansDisjoint`, header-preservation, and non-104/non-160
`IncPoolLedgerInv` preservation helpers reused across Ops 4, 7, and 8.
-/

namespace Percolator.Verify.AbstractIncClaimOp4Aux

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule
open Percolator.Verify.AbstractIncClaimLayout
open Percolator.Verify.AbstractIncClaimFrame
open Percolator.Verify.AbstractIncClaimOp5Pres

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
    SpanValid (AccountView.dataPtr (incSlotOf c metas sg k)) sz :=
  AbstractGovToIncDefs.slot_dataSpan_valid (pid := pid) hB hk hndk (by omega)

theorem slot_spansDisjoint {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hndi : ((txAccSpecs c metas sg)[i]'((txAccSpecs_length c metas sg).symm ▸ hi)).isDup = false)
    (hndj : ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false)
    {szi szj : UInt64} (hSi : (c.acctOrEmpty (metas[i]'hi).key).data.size = szi.toNat)
    (hSj : (c.acctOrEmpty (metas[j]'hj).key).data.size = szj.toNat) :
    spansDisjoint (AccountView.dataPtr (incSlotOf c metas sg i)) szi
      (AccountView.dataPtr (incSlotOf c metas sg j)) szj :=
  AbstractGovToIncDefs.slots_dataSpan_disj (pid := pid) hB hi hj hne hndi hndj (by omega) (by omega)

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
  exact nonDup_slot_disj_slotBody (pid := pid) hB hi hj hne hndi hndj hx ⟨by omega, by omega⟩

theorem slot_sz_of_dataLen {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas sg ix)
    {k : Nat} (hk : k < metas.length)
    (hndk : ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false)
    {sz : UInt64}
    (hLen : (serializeTx c metas sg ix pid).readU64 (incSlotOf c metas sg k + ABI.accDataLenOffset) = sz) :
    (c.acctOrEmpty (metas[k]'hk).key).data.size = sz.toNat :=
  AbstractGovOpTailA.slot_size_of_read hB hk hndk hLen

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
  have hSzA : ∀ {ch : Chain} {k : Pubkey} {a : ChainAcct} {n : Nat}, ch.accts k = some a → a.data.size = n →
      (ch.acctOrEmpty k).data.size = n := fun ha hs => by simpa [Chain.acctOrEmpty, ha] using hs
  have hPoolSame := hClean cfg.poolKey fun hd => (hDirtySz _ hd).1 inv.poolLive.size
  refine inv_of_unchanged_incProg inv hSlot hCfgOk ⟨hPoolSame.1 inv.poolLive.exists_, hPoolSame.2⟩
    (fun k hk => by
      by_cases hd : dirty k
      · obtain ⟨⟨a, ha, _, hSza, _⟩, _⟩ := hk
        exact ((hDirtySz k hd).2.2.1 (hSzA ha hSza)).elim
      · have hS := hClean k hd
        exact (isLivePoolFor_iff_of_same hS.1 hS.2.1 hS.2.2).mp hk)
    (fun k => by
      by_cases hd : dirty k
      · exact ⟨fun ⟨a, ha, _, hSza, _⟩ => ((hDirtySz k hd).2.2.2 (hSzA ha hSza)).elim,
          fun ⟨a, ha, _, hSza, _⟩ => ((hDirtySz k hd).2.1 (hSzA ha hSza)).elim⟩
      · have hS := hClean k hd
        exact isLiveChkFor_iff_of_same hS.1 hS.2.1 hS.2.2)
    (fun k hk => (hClean k fun hd => by
      obtain ⟨a, ha, _, hSza, _⟩ := inv.chks.sound k hk
      exact (hDirtySz k hd).2.1 (hSzA ha hSza)).2.2)

end Percolator.Verify.AbstractIncClaimOp4Aux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncClaimOp4Aux."
