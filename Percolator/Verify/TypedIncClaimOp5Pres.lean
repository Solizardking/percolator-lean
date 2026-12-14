import Percolator.Verify.TypedIncClaimAllocTail

/-!
# Chain-Level Invariant Preservation for Op 5 (`AllocRecord`)

Provides general `commitTx` readback lifting lemmas (`isLivePoolFor_iff_of_same`,
`isLiveChkFor_iff_of_same`, `acct_same_of_slotBody`) and proves `op5_allocRecord_preserves_inv`.
-/

namespace Percolator.Verify.TypedIncClaimOp5Pres

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedIncClaimLayout
open Percolator.Verify.TypedIncClaimFrame
open Percolator.Verify.TypedIncClaimAllocTail

theorem isLivePoolFor_iff_of_same {cfg : IncPoolCfg} {c c' : Chain} {k : Pubkey}
    (hSome : (c.accts k).isSome = true → (c'.accts k).isSome = true)
    (hOwn : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner)
    (hData : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) :
    isLivePoolFor cfg c' k ↔ isLivePoolFor cfg c k := by
  have hL : ∀ (ch ch' : Chain),
      ((ch.accts k).isSome = true → (ch'.accts k).isSome = true) →
      (ch'.acctOrEmpty k).owner = (ch.acctOrEmpty k).owner →
      (ch'.acctOrEmpty k).data = (ch.acctOrEmpty k).data →
      isLivePoolFor cfg ch k → isLivePoolFor cfg ch' k := by
    intro ch ch' hS hO hD ⟨⟨a, ha, hOa, hSza, hMa⟩, hC, hT, hE⟩
    have hEx' : (ch'.accts k).isSome = true := hS (by
      rw [ha]
      rfl)
    cases hA' : ch'.accts k with
    | none =>
      rw [hA'] at hEx'
      cases hEx'
    | some a' =>
      have hAEq : ch.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, ha]
      have hAEq' : ch'.acctOrEmpty k = a' := by simp [Chain.acctOrEmpty, hA']
      rw [hAEq, hAEq'] at hO hD
      refine ⟨⟨a', hA', hO.trans hOa, (congrArg ByteArray.size hD).trans hSza, ?_⟩, ?_, ?_, ?_⟩
      · rw [hD]
        exact hMa
      · unfold poolRecord
        rw [hAEq', hD, ← hAEq]
        exact hC
      · unfold poolRecord
        rw [hAEq', hD, ← hAEq]
        exact hT
      · unfold poolRecord
        rw [hAEq', hD, ← hAEq]
        exact hE
  constructor
  · intro h'
    have hEx : (c.accts k).isSome = true := by
      cases hA : c.accts k with
      | some _ => rfl
      | none =>
        have hSz0 : (c.acctOrEmpty k).data.size = 0 := by simp [Chain.acctOrEmpty, hA]
        obtain ⟨⟨a', ha', -, hSza', -⟩, -⟩ := h'
        have hAEq' : c'.acctOrEmpty k = a' := by simp [Chain.acctOrEmpty, ha']
        have hEqSz : a'.data.size = 0 := by
          rw [← hAEq', hData]
          exact hSz0
        exact absurd (hEqSz.symm.trans hSza') (by decide)
    exact hL c' c (fun _ => hEx) hOwn.symm hData.symm h'
  · exact hL c c' hSome hOwn hData

theorem isLiveChkFor_iff_of_same {cfg : IncPoolCfg} {c c' : Chain} {k : Pubkey}
    (hSome : (c.accts k).isSome = true → (c'.accts k).isSome = true)
    (hOwn : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner)
    (hData : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) :
    isLiveChkFor cfg c' k ↔ isLiveChkFor cfg c k := by
  have hL : ∀ (ch ch' : Chain),
      ((ch.accts k).isSome = true → (ch'.accts k).isSome = true) →
      (ch'.acctOrEmpty k).owner = (ch.acctOrEmpty k).owner →
      (ch'.acctOrEmpty k).data = (ch.acctOrEmpty k).data →
      isLiveChkFor cfg ch k → isLiveChkFor cfg ch' k := by
    intro ch ch' hS hO hD ⟨a, ha, hOa, hSza, hMa, hC, hT, hE⟩
    have hEx' : (ch'.accts k).isSome = true := hS (by
      rw [ha]
      rfl)
    cases hA' : ch'.accts k with
    | none =>
      rw [hA'] at hEx'
      cases hEx'
    | some a' =>
      have hAEq : ch.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, ha]
      have hAEq' : ch'.acctOrEmpty k = a' := by simp [Chain.acctOrEmpty, hA']
      rw [hAEq, hAEq'] at hO hD
      refine ⟨a', hA', hO.trans hOa, (congrArg ByteArray.size hD).trans hSza, ?_, ?_, ?_, ?_⟩
      · rw [hD]
        exact hMa
      · rw [hD]
        exact hC
      · rw [hD]
        exact hT
      · rw [hD]
        exact hE
  constructor
  · intro h'
    have hEx : (c.accts k).isSome = true := by
      cases hA : c.accts k with
      | some _ => rfl
      | none =>
        have hSz0 : (c.acctOrEmpty k).data.size = 0 := by simp [Chain.acctOrEmpty, hA]
        obtain ⟨a', ha', -, hSza', -⟩ := h'
        have hAEq' : c'.acctOrEmpty k = a' := by simp [Chain.acctOrEmpty, ha']
        have hEqSz : a'.data.size = 0 := by
          rw [← hAEq', hData]
          exact hSz0
        exact absurd (hEqSz.symm.trans hSza') (by decide)
    exact hL c' c (fun _ => hEx) hOwn.symm hData.symm h'
  · exact hL c c' hSome hOwn hData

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
  obtain ⟨h1lt, hnd1, hOwn1Orig, hOtherBody, hZero1⟩ := allocRecord_slot_effects hB hOk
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
  have h1NotLive : ¬ isLivePoolFor cfg (commitTx c metas sg sPost) (metas[1]'h1lt).key ∧
      ¬ isLiveChkFor cfg (commitTx c metas sg sPost) (metas[1]'h1lt).key := by
    by_cases hW : metaIsWritable metas (metas[1]'h1lt).key = true
    · have hCommit := commitTx_writable_at_slot c metas sg sPost hW h1lt rfl hnd1
      let a' := readChainAcctFromSlot sPost (metas[1]'h1lt).key (incSlotOf c metas sg 1)
        (c.acctOrEmpty (metas[1]'h1lt).key).executable
      have hAc : (commitTx c metas sg sPost).accts (metas[1]'h1lt).key = some a' := hCommit
      rcases hZero1 with hOwnZ | hLenZ | hHeadZ
      · exact ⟨fun ⟨⟨a, ha, hOa, _, _⟩, _, _, _⟩ => by
          have hae : a = a' := Option.some.inj (ha.symm.trans hAc)
          exact hNotSys (hOa.symm.trans (hae ▸ hOwnZ)),
        fun ⟨a, ha, hOa, _, _, _, _, _⟩ => by
          have hae : a = a' := Option.some.inj (ha.symm.trans hAc)
          exact hNotSys (hOa.symm.trans (hae ▸ hOwnZ))⟩
      · have hSz0 : a'.data.size = 0 := by
          rw [readChainAcctFromSlot_size, hLenZ]
          rfl
        exact ⟨fun ⟨⟨a, ha, _, hSza, _⟩, _, _, _⟩ => by
          have hae : a = a' := Option.some.inj (ha.symm.trans hAc)
          rw [hae, hSz0] at hSza
          exact absurd hSza (by decide),
        fun ⟨a, ha, _, hSza, _, _, _, _⟩ => by
          have hae : a = a' := Option.some.inj (ha.symm.trans hAc)
          rw [hae, hSz0] at hSza
          exact absurd hSza (by decide)⟩
      · have hB0 : ∀ n, 0 < n → a'.data.size = n → byteArrayRead a'.data 0 = 0 := fun n hPos hSz => by
          have hPos' : 0 < (sPost.readU64 (incSlotOf c metas sg 1 + ABI.accDataLenOffset)).toNat := by
            rw [readChainAcctFromSlot_size] at hSz
            omega
          exact (readChainAcctFromSlot_byte sPost _ _ _ 0 hPos').trans (by
            rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0]
            exact hHeadZ)
        exact ⟨fun ⟨⟨a, ha, _, hSza, hMa⟩, _, _, _⟩ => by
          have hae : a = a' := Option.some.inj (ha.symm.trans hAc)
          subst hae
          exact magic_ne_of_head_zero (hB0 104 (by decide) hSza) (by decide) hMa,
        fun ⟨a, ha, _, hSza, hMa, _, _, _⟩ => by
          have hae : a = a' := Option.some.inj (ha.symm.trans hAc)
          subst hae
          exact magic_ne_of_head_zero (hB0 160 (by decide) hSza) (by decide) hMa⟩
    · have hEq := commitTx_not_writable_eq c metas sg sPost (k := (metas[1]'h1lt).key) (Bool.eq_false_iff.mpr hW)
      have hOwnEq : ∀ a, (commitTx c metas sg sPost).accts (metas[1]'h1lt).key = some a →
          a.owner = Pubkey.zero := fun a ha => by
        rw [hEq] at ha
        have : c.acctOrEmpty (metas[1]'h1lt).key = a := by simp [Chain.acctOrEmpty, ha]
        exact this ▸ hOwn1Orig
      exact ⟨fun ⟨⟨a, ha, hOa, _, _⟩, _, _, _⟩ => hNotSys (hOa.symm.trans (hOwnEq a ha)),
        fun ⟨a, ha, hOa, _, _, _, _, _⟩ => hNotSys (hOa.symm.trans (hOwnEq a ha))⟩
  have hCfgNe1 : cfg.cfgKey ≠ (metas[1]'h1lt).key := fun h =>
    hNotSys (inv.cfgLive.ownerProg.symm.trans (h ▸ hOwn1Orig))
  have hPoolNe1 : cfg.poolKey ≠ (metas[1]'h1lt).key := fun h =>
    hNotSys (inv.poolLive.ownerProg.symm.trans (h ▸ hOwn1Orig))
  have hCfgSame := hOtherAcct cfg.cfgKey hCfgNe1
  have hPoolSame := hOtherAcct cfg.poolKey hPoolNe1
  refine inv_of_unchanged_incProg inv (Nat.le_refl _)
    ⟨{
      exists_ := hCfgSame.1 inv.cfgLive.exists_
      ownerProg := hCfgSame.2.1.trans inv.cfgLive.ownerProg
      size := (congrArg ByteArray.size hCfgSame.2.2).trans inv.cfgLive.size
      magic := by
        unfold cfgRecord
        rw [hCfgSame.2.2]
        exact inv.cfgLive.magic
      bump := by
        unfold cfgRecord
        rw [hCfgSame.2.2]
        exact inv.cfgLive.bump
      mint := by
        unfold cfgRecord
        rw [hCfgSame.2.2]
        exact inv.cfgLive.mint
      epochLenGe2 := by
        unfold cfgRecord
        rw [hCfgSame.2.2]
        exact inv.cfgLive.epochLenGe2
      claimOpenFit := by
        unfold cfgClaimOpenSlot cfgRecord
        rw [hCfgSame.2.2]
        exact inv.cfgLive.claimOpenFit
    }, by
      unfold cfgClaimOpenSlot cfgRecord
      rw [hCfgSame.2.2], by
      unfold cfgRecord
      rw [hCfgSame.2.2]⟩
    ⟨hPoolSame.1 inv.poolLive.exists_, hPoolSame.2.1, hPoolSame.2.2⟩
    (fun k hk => by
      by_cases h1 : k = (metas[1]'h1lt).key
      · exact (h1NotLive.1 (h1 ▸ hk)).elim
      · have hS := hOtherAcct k h1
        exact (isLivePoolFor_iff_of_same hS.1 hS.2.1 hS.2.2).mp hk)
    (fun k => by
      by_cases h1 : k = (metas[1]'h1lt).key
      · subst h1
        refine ⟨fun h => (h1NotLive.2 h).elim, fun ⟨a, ha, hOa, _, _, _, _, _⟩ => ?_⟩
        have hEq : c.acctOrEmpty (metas[1]'h1lt).key = a := by simp [Chain.acctOrEmpty, ha]
        exact (hNotSys (hOa.symm.trans (hEq ▸ hOwn1Orig))).elim
      · have hS := hOtherAcct k h1
        exact isLiveChkFor_iff_of_same hS.1 hS.2.1 hS.2.2)
    (fun k hk => by
      have hne : k ≠ (metas[1]'h1lt).key := fun h1 => by
        obtain ⟨a, ha, hOa, -⟩ := inv.chks.sound k hk
        have hEq : c.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, ha]
        exact hNotSys (hOa.symm.trans (hEq ▸ h1 ▸ hOwn1Orig))
      exact (hOtherAcct k hne).2.2)

end Percolator.Verify.TypedIncClaimOp5Pres

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimOp5Pres."
