import Percolator.Verify.AbstractIncClaimAllocTail

/-!
# Chain-Level Invariant Preservation for Op 5 (`AllocRecord`)

Provides general `commitTx` readback lifting lemmas (`isLivePoolFor_iff_of_same`,
`isLiveChkFor_iff_of_same`, `acct_same_of_slotBody`) and proves `op5_allocRecord_preserves_inv`.
-/

namespace Percolator.Verify.AbstractIncClaimOp5Pres

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule
open Percolator.Verify.AbstractIncClaimLayout
open Percolator.Verify.AbstractIncClaimFrame
open Percolator.Verify.AbstractIncClaimAllocTail

private theorem acct_some_of_same {c c' : Chain} {k : Pubkey} {a : ChainAcct}
    (hOwn : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner)
    (hData : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data)
    (ha : c.accts k = some a) (hSome : (c'.accts k).isSome = true) :
    ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data := by
  have hEq : c.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, ha]
  cases hA' : c'.accts k with
  | none =>
    rw [hA'] at hSome
    cases hSome
  | some a' =>
    have hEq' : c'.acctOrEmpty k = a' := by simp [Chain.acctOrEmpty, hA']
    rw [hEq, hEq'] at hOwn hData
    exact ⟨a', rfl, hOwn, hData⟩

private theorem isSome_of_same_data {c c' : Chain} {k : Pubkey} {a' : ChainAcct}
    (hData : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data)
    (ha' : c'.accts k = some a') (hSz : a'.data.size ≠ 0) : (c.accts k).isSome = true := by
  cases hA : c.accts k with
  | some _ => rfl
  | none =>
    have hEq' : c'.acctOrEmpty k = a' := by simp [Chain.acctOrEmpty, ha']
    have hSz0 : (c.acctOrEmpty k).data.size = 0 := by simp [Chain.acctOrEmpty, hA]
    rw [hEq'] at hData
    exact absurd ((congrArg ByteArray.size hData).trans hSz0) hSz

theorem isLivePoolFor_iff_of_same {cfg : IncPoolCfg} {c c' : Chain} {k : Pubkey}
    (hSome : (c.accts k).isSome = true → (c'.accts k).isSome = true)
    (hOwn : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner)
    (hData : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) :
    isLivePoolFor cfg c' k ↔ isLivePoolFor cfg c k := by
  have hRec : poolRecord c' k = poolRecord c k := congrArg EpochPool.readBytes hData
  constructor
  · intro ⟨⟨a', ha', hOa, hSza, hMa⟩, hC, hT, hE⟩
    obtain ⟨a, ha, hO, hD⟩ := acct_some_of_same hOwn.symm hData.symm ha'
      (isSome_of_same_data hData ha' fun h0 => absurd (hSza.symm.trans h0) (by decide))
    rw [hRec] at hC hT hE
    rw [← hD] at hSza hMa
    exact ⟨⟨a, ha, hO.trans hOa, hSza, hMa⟩, hC, hT, hE⟩
  · intro ⟨⟨a, ha, hOa, hSza, hMa⟩, hC, hT, hE⟩
    obtain ⟨a', ha', hO, hD⟩ := acct_some_of_same hOwn hData ha (hSome (ha ▸ rfl))
    rw [← hRec] at hC hT hE
    rw [← hD] at hSza hMa
    exact ⟨⟨a', ha', hO.trans hOa, hSza, hMa⟩, hC, hT, hE⟩

theorem isLiveChkFor_iff_of_same {cfg : IncPoolCfg} {c c' : Chain} {k : Pubkey}
    (hSome : (c.accts k).isSome = true → (c'.accts k).isSome = true)
    (hOwn : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner)
    (hData : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) :
    isLiveChkFor cfg c' k ↔ isLiveChkFor cfg c k := by
  constructor
  · intro ⟨a', ha', hOa, hSza, hRest⟩
    obtain ⟨a, ha, hO, hD⟩ := acct_some_of_same hOwn.symm hData.symm ha'
      (isSome_of_same_data hData ha' fun h0 => absurd (hSza.symm.trans h0) (by decide))
    rw [← hD] at hSza hRest
    exact ⟨a, ha, hO.trans hOa, hSza, hRest⟩
  · intro ⟨a, ha, hOa, hSza, hRest⟩
    obtain ⟨a', ha', hO, hD⟩ := acct_some_of_same hOwn hData ha (hSome (ha ▸ rfl))
    rw [← hD] at hSza hRest
    exact ⟨a', ha', hO.trans hOa, hSza, hRest⟩

theorem acct_same_of_slotBody {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState} (hB : AgaveTxBounds c metas sg ix) {k : Pubkey}
    (hBody : ∀ j (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
      ∀ x, SlotBody (incSlotOf c metas sg j) (c.acctOrEmpty k).data.size x →
        sPost.mem x = (serializeTx c metas sg ix pid).mem x) :
    ((c.accts k).isSome = true → ((commitTx c metas sg sPost).accts k).isSome = true) ∧
    ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
    ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := by
  by_cases hW : metaIsWritable metas k = true
  · obtain ⟨j, hj, hkj, hndj, hCommit⟩ := commitTx_writable_slot c metas sg sPost hW
    have hPres := slotBody_preserves_acct (pid := pid) hB hj hndj hkj
      (c.acctOrEmpty k).executable (hBody j hj hkj hndj)
    refine ⟨fun _ => by
      rw [hCommit]
      rfl, ?_, ?_⟩
    · simp only [Chain.acctOrEmpty, hCommit]
      exact hPres.1
    · simp only [Chain.acctOrEmpty, hCommit]
      exact hPres.2
  · have hEq := commitTx_not_writable_eq c metas sg sPost (k := k) (Bool.eq_false_iff.mpr hW)
    exact ⟨fun h => by
      rw [hEq]
      exact h, by simp [Chain.acctOrEmpty, hEq], by simp [Chain.acctOrEmpty, hEq]⟩

theorem op5_allocRecord_preserves_inv {cfg : IncPoolCfg} {keys : List Pubkey} {cs : List Nat}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hNotSys : cfg.incProg ≠ Pubkey.zero)
    (inv : IncPoolLedgerInv cfg keys cs c)
    (hOk : handleAllocRecord ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
    IncPoolLedgerInv cfg keys cs (commitTx c metas sg sPost) := by
  obtain ⟨h1lt, hnd1, hSz1, hOtherBody, hZero1⟩ := allocRecord_slot_effects hB hNotSys hOk
  have hOtherAcct : ∀ k, k ≠ (metas[1]'h1lt).key →
      ((c.accts k).isSome = true → ((commitTx c metas sg sPost).accts k).isSome = true) ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    intro k hne1
    refine acct_same_of_slotBody (pid := cfg.incProg) hB fun j hj hkj hndj x hx => ?_
    have hjne1 : j ≠ 1 := fun h => hne1 (hkj.symm.trans (by
      subst h
      rfl))
    exact hOtherBody j hj hndj hjne1 x (hkj.symm ▸ hx)
  have hOrig : ∀ a, c.accts (metas[1]'h1lt).key = some a → a.data.size = 0 := fun a ha => by
    have hEq : c.acctOrEmpty (metas[1]'h1lt).key = a := by simp [Chain.acctOrEmpty, ha]
    exact hEq ▸ hSz1
  have hDead : ∀ a, (commitTx c metas sg sPost).accts (metas[1]'h1lt).key = some a → 4 ≤ a.data.size →
      byteArrayReadU32 a.data 0 = 0 := fun a ha hSz => by
    by_cases hW : metaIsWritable metas (metas[1]'h1lt).key = true
    · cases Option.some.inj ((commitTx_writable_at_slot c metas sg sPost hW h1lt rfl hnd1).symm.trans ha)
      have hLen : 4 ≤ (sPost.readU64 (incSlotOf c metas sg 1 + ABI.accDataLenOffset)).toNat := by
        rw [readChainAcctFromSlot_size] at hSz
        exact hSz
      have hByte := fun b (hb : b < 4) =>
        (readChainAcctFromSlot_byte sPost (metas[1]'h1lt).key (incSlotOf c metas sg 1)
          (c.acctOrEmpty (metas[1]'h1lt).key).executable b (by omega)).trans (hZero1 b hb (by omega))
      unfold byteArrayReadU32
      rw [hByte 0 (by decide), hByte 1 (by decide), hByte 2 (by decide), hByte 3 (by decide)]
      rfl
    · rw [commitTx_not_writable_eq c metas sg sPost (k := (metas[1]'h1lt).key) (Bool.eq_false_iff.mpr hW)] at ha
      rw [hOrig a ha] at hSz
      omega
  have h1NotLive : ¬ isLivePoolFor cfg (commitTx c metas sg sPost) (metas[1]'h1lt).key ∧
      ¬ isLiveChkFor cfg (commitTx c metas sg sPost) (metas[1]'h1lt).key :=
    ⟨fun ⟨⟨a, ha, _, hSza, hMa⟩, _⟩ => absurd (hMa.symm.trans (hDead a ha (hSza.symm ▸ by decide))) (by decide),
      fun ⟨a, ha, _, hSza, hMa, _⟩ => absurd (hMa.symm.trans (hDead a ha (hSza.symm ▸ by decide))) (by decide)⟩
  have hCfgNe1 : cfg.cfgKey ≠ (metas[1]'h1lt).key := fun h =>
    absurd ((h ▸ hSz1).symm.trans inv.cfgLive.size) (by decide)
  have hPoolNe1 : cfg.poolKey ≠ (metas[1]'h1lt).key := fun h =>
    absurd ((h ▸ hSz1).symm.trans inv.poolLive.size) (by decide)
  have hCfgSame := hOtherAcct cfg.cfgKey hCfgNe1
  have hPoolSame := hOtherAcct cfg.poolKey hPoolNe1
  have hRecC : cfgRecord (commitTx c metas sg sPost) cfg.cfgKey = cfgRecord c cfg.cfgKey :=
    congrArg IncentiveConfig.readBytes hCfgSame.2.2
  have hOpen : cfgClaimOpenSlot cfg (commitTx c metas sg sPost) = cfgClaimOpenSlot cfg c := by
    unfold cfgClaimOpenSlot
    rw [hRecC]
  refine inv_of_unchanged_incProg inv (Nat.le_refl _)
    ⟨{
      exists_ := hCfgSame.1 inv.cfgLive.exists_
      ownerProg := hCfgSame.2.1.trans inv.cfgLive.ownerProg
      size := (congrArg ByteArray.size hCfgSame.2.2).trans inv.cfgLive.size
      magic := hRecC ▸ inv.cfgLive.magic
      bump := hRecC ▸ inv.cfgLive.bump
      mint := hRecC ▸ inv.cfgLive.mint
      epochLenGe2 := hRecC ▸ inv.cfgLive.epochLenGe2
      claimOpenFit := hOpen ▸ inv.cfgLive.claimOpenFit
    }, hOpen, congrArg IncentiveConfig.terminalEpochMint hRecC⟩
    ⟨hPoolSame.1 inv.poolLive.exists_, hPoolSame.2.1, hPoolSame.2.2⟩
    (fun k hk => by
      by_cases h1 : k = (metas[1]'h1lt).key
      · exact (h1NotLive.1 (h1 ▸ hk)).elim
      · have hS := hOtherAcct k h1
        exact (isLivePoolFor_iff_of_same hS.1 hS.2.1 hS.2.2).mp hk)
    (fun k => by
      by_cases h1 : k = (metas[1]'h1lt).key
      · subst h1
        exact ⟨fun h => (h1NotLive.2 h).elim, fun ⟨a, ha, _, hSza, _⟩ =>
          absurd ((hOrig a ha).symm.trans hSza) (by decide)⟩
      · have hS := hOtherAcct k h1
        exact isLiveChkFor_iff_of_same hS.1 hS.2.1 hS.2.2)
    (fun k hk => by
      have hne : k ≠ (metas[1]'h1lt).key := fun h1 => by
        obtain ⟨a, ha, -, hSza, -⟩ := inv.chks.sound k hk
        exact absurd ((hOrig a (h1 ▸ ha)).symm.trans hSza) (by decide)
      exact (hOtherAcct k hne).2.2)

end Percolator.Verify.AbstractIncClaimOp5Pres

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncClaimOp5Pres."
