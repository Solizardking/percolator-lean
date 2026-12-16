import Percolator.Verify.AbstractSameSlotPoolVaultPres

/-!
Shared committed-field readback for `PercolatorVault` queue operations
(Op 5 `RequestWithdrawVault` and Op 6 `CancelWithdrawVault`).
-/

namespace Percolator.Verify.AbstractSameSlotPoolVaultQueueHelper

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractSameSlotPoolTypes Percolator.Verify.AbstractSameSlotPoolTrace
open Percolator.Verify.AbstractSameSlotPoolVaultPres

private theorem queue_clean {a sa da wa b sb off width : Ptr} {s t : SvmState}
    (ha : SpanValid a sa) (disj : spansDisjoint a sa b sb)
    (frame : MemStackOr s t (fun x => inSpan (a + da) wa x ∨ inSpan b sb x))
    (h1 : da.toNat + wa.toNat ≤ sa.toNat) (hfit : off.toNat + width.toNat ≤ da.toNat) :
    AccMemUnchanged s t (a + off) width := by
  intro x hx
  have sub : inSpan a sa x := ha.inSpan_sub (by omega) hx
  apply (frame x _).symm
  rintro (hstk | h0 | h1')
  · exact Nat.not_lt_of_ge (Nat.le_trans ha.1 sub.1) hstk
  · have hlim := ha.2
    have h1a := u64_add_toNat_noWrap (a := a) (b := off) (by omega)
    have h2a := u64_add_toNat_noWrap (a := a) (b := da) (by omega)
    unfold inSpan at hx h0
    rw [h1a] at hx
    rw [h2a] at h0
    omega
  · unfold spansDisjoint at disj
    unfold inSpan at sub h1'
    omega

private theorem slot_post_eq_pre_u64 {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {n : Nat} {t : SvmState}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n) (ndj : b.nonDup j = true)
    (rb : TxCommitFrame.SlotReadback b t j) (off : Ptr) (hfit : off.toNat + 8 ≤ (b.acct j).data.size)
    (hclean : AccMemUnchanged b.sPre t (b.dataPtr j.val + off) 8) :
    byteArrayReadU64 ((commitTx c metas signers t).acctOrEmpty (b.key j)).data off.toNat =
      byteArrayReadU64 (c.acctOrEmpty (b.key j)).data off.toNat := by
  have hlim := rb.span_valid.2
  have hadd := u64_add_toNat_noWrap (a := b.dataPtr j.val) (b := off) (by omega)
  exact (slot_post_readU64 b ndj rb (fun _ _ => rfl) off hfit).trans
    ((readU64_eq_of_memEqRange (by omega) (fun x hx => (hclean x hx).symm)).trans
      (slot_pre_readU64 b ndj (s := b.sPre) rfl off hfit))

theorem vault_queue_commit_common {p : Pool} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {n : Nat} {t : SvmState}
    (b : TxSlotBundle c metas signers ix p.program n) (hn : 2 ≤ n) (hk : p.kind = .vault)
    (inv : PoolLedger p c) (nd : ∀ i, b.nonDup i = true)
    (vsz : (b.acct ⟨0, by omega⟩).data.size = PvOff.size.toNat)
    (rsz : (b.acct ⟨1, by omega⟩).data.size = PvRecOff.size.toNat)
    (vw : b.sPre.readU8 (b.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0)
    (rw1 : b.sPre.readU8 (b.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0)
    (vs : SpanValid (b.dataPtr 0) PvOff.size) (rs : SpanValid (b.dataPtr 1) PvRecOff.size)
    (disj : spansDisjoint (b.dataPtr 0) PvOff.size (b.dataPtr 1) PvRecOff.size)
    (frame : MemStackOr b.sPre t (fun x => inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8 x ∨
      inSpan (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) 64 x)) :
    let post := commitTx c metas signers t
    let i1 : Fin n := ⟨1, by omega⟩
    timing p post = timing p c ∧ (∀ r, r ≠ b.key i1 → rights p post r ≤ rights p c r) ∧
      liveReceiptB vaultReceiptLayout p.program p.key post (b.key i1) =
        liveReceiptB vaultReceiptLayout p.program p.key c (b.key i1) ∧
      byteArrayReadPubkey (post.acctOrEmpty (b.key i1)).data PvRecOff.owner.toNat =
        byteArrayReadPubkey (c.acctOrEmpty (b.key i1)).data PvRecOff.owner.toNat ∧
      byteArrayReadU64 (post.acctOrEmpty (b.key i1)).data PvRecOff.shares.toNat =
        byteArrayReadU64 (c.acctOrEmpty (b.key i1)).data PvRecOff.shares.toNat ∧
      byteArrayReadU64 (post.acctOrEmpty (b.key i1)).data PvRecOff.lastDepositSlot.toNat =
        byteArrayReadU64 (c.acctOrEmpty (b.key i1)).data PvRecOff.lastDepositSlot.toNat ∧
      (∀ off : Ptr, off.toNat + 8 ≤ PvRecOff.size.toNat →
        byteArrayReadU64 (post.acctOrEmpty (b.key i1)).data off.toNat = t.readU64 (b.dataPtr 1 + off)) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have dframe : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1]) := frame.weaken fun x hx => by
    rcases hx with h0 | h1
    · have hs := vs.inSpan_sub (by decide) h0
      refine ⟨⟨0, by omega⟩, by simp, nd ⟨0, by omega⟩, ?_⟩
      change inSpanNat (b.dataPtr 0) ((b.acct ⟨0, by omega⟩).data.size + 10240) x
      rw [vsz]
      exact ⟨hs.1, Nat.lt_of_lt_of_le hs.2 (Nat.add_le_add_left (by decide) _)⟩
    · have hs := rs.inSpan_sub (by decide) h1
      refine ⟨⟨1, by omega⟩, by simp, nd ⟨1, by omega⟩, ?_⟩
      change inSpanNat (b.dataPtr 1) ((b.acct ⟨1, by omega⟩).data.size + 10240) x
      rw [rsz]
      exact ⟨hs.1, Nat.lt_of_lt_of_le hs.2 (Nat.add_le_add_left (by decide) _)⟩
  have aframe : AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => k = b.key i0 ∨ k = b.key i1) :=
    AgaveAuto.accountFrame_of_avoid b.hB rfl dframe (AgaveAuto.SlotsAvoid.of_dirtyDataSlots fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      exact hi.elim (fun h => Or.inl (congrArg b.key (Fin.ext h))) (fun h => Or.inr (congrArg b.key (Fin.ext h))))
  have rb0 : TxCommitFrame.SlotReadback b t i0 :=
    (TxCommitFrame.readback_of_header ⟨nd i0, (b.slot_info (nd i0)).2.2.2.2.2.2.2.2.1.mp vw⟩
      (b.hdr_unchanged_of_inDirtyDataSlots dframe (nd i0))).1
  have rb1 : TxCommitFrame.SlotReadback b t i1 :=
    (TxCommitFrame.readback_of_header ⟨nd i1, (b.slot_info (nd i1)).2.2.2.2.2.2.2.2.1.mp rw1⟩
      (b.hdr_unchanged_of_inDirtyDataSlots dframe (nd i1))).1
  have fV := frame.weaken fun _ => Or.imp id (rs.inSpan_sub (by decide))
  have fR : MemStackOr b.sPre t (fun x => inSpan (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) 64 x ∨
      inSpan (b.dataPtr 0) PvOff.size x) :=
    frame.weaken fun _ hx => hx.elim (fun h => Or.inr (vs.inSpan_sub (by decide) h)) Or.inl
  have hV64 (off : Ptr) (hfit : off.toNat + 8 ≤ 296) := slot_post_eq_pre_u64 b i0 (nd i0) rb0 off
    (by rw [vsz]
        change off.toNat + 8 ≤ 304
        omega) (queue_clean vs disj fV (by decide) hfit)
  have hrClean (off width : Ptr) (hfit : off.toNat + width.toNat ≤ 88) :=
    queue_clean rs disj.symm fR (by decide) hfit
  have hR64 (off : Ptr) (hfit : off.toNat + 8 ≤ 88) := slot_post_eq_pre_u64 b i1 (nd i1) rb1 off
    (by rw [rsz]
        change off.toNat + 8 ≤ 152
        omega) (hrClean off 8 hfit)
  have hrs := rs.2
  have hRPk (off : Ptr) (hfit : off.toNat + 32 ≤ 88) :
      byteArrayReadPubkey ((commitTx c metas signers t).acctOrEmpty (b.key i1)).data off.toNat =
        byteArrayReadPubkey (c.acctOrEmpty (b.key i1)).data off.toNat := by
    have hfit' : off.toNat + 32 ≤ (b.acct i1).data.size := by
      rw [rsz]
      change off.toNat + 32 ≤ 152
      omega
    change (b.dataPtr 1).toNat + 152 < 2 ^ 64 at hrs
    have hadd := u64_add_toNat_noWrap (a := b.dataPtr 1) (b := off) (by omega)
    exact (slot_post_readPubkey b (nd i1) rb1 (fun _ _ => rfl) off hfit').trans
      ((readPubkey_eq_of_memEqRange (by omega) (fun x hx => (hrClean off 32 hfit x hx).symm)).trans
        (slot_pre_readPubkey b (nd i1) (s := b.sPre) rfl off hfit'))
  have hRMag : byteArrayReadU32 ((commitTx c metas signers t).acctOrEmpty (b.key i1)).data 0 =
      byteArrayReadU32 (c.acctOrEmpty (b.key i1)).data 0 := by
    have hfit0 : (0 : UInt64).toNat + 4 ≤ (b.acct i1).data.size := by
      rw [rsz]
      decide
    change (b.dataPtr 1).toNat + 152 < 2 ^ 64 at hrs
    exact (slot_post_readU32 b (nd i1) rb1 (fun _ _ => rfl) 0 hfit0).trans
      ((readU32_eq_of_memEqRange (by
        rw [u64_add_0]
        omega) (fun x hx => (hrClean 0 4 (by decide) x hx).symm)).trans
        (slot_pre_readU32 b (nd i1) (s := b.sPre) rfl 0 hfit0))
  have hpNe1 : p.key ≠ b.key i1 := fun eq => by
    obtain ⟨_, _, invLed⟩ := vault_live_of_ledger hk inv
    obtain ⟨va, hva, _, hvaSz, _⟩ := invLed.vaultLive
    have hsz : (b.acct i1).data.size = PvOff.size.toNat := by
      change (c.acctOrEmpty (b.key i1)).data.size = PvOff.size.toNat
      rw [← eq, AgaveAuto.acctOrEmpty_eq_of_lookup hva, hvaSz]
    exact (by decide : PvRecOff.size.toNat ≠ PvOff.size.toNat) (rsz ▸ hsz)
  have htim : timing p (commitTx c metas signers t) = timing p c := by
    by_cases hp0 : p.key = b.key i0
    · unfold timing
      rw [hp0]
      simp only [hk, hV64 PvOff.lockupSlots (by decide), hV64 PvOff.withdrawDelaySlots (by decide)]
    · exact timing_eq_of_frame aframe (fun h => h.elim hp0 hpNe1)
  have hlive1 : liveReceiptB vaultReceiptLayout p.program p.key (commitTx c metas signers t) (b.key i1) =
      liveReceiptB vaultReceiptLayout p.program p.key c (b.key i1) := by
    obtain ⟨a, ha⟩ : ∃ a, c.accts (b.key i1) = some a := by
      cases h : c.accts (b.key i1) with
      | some a => exact ⟨a, rfl⟩
      | none =>
          have hz : (c.acctOrEmpty (b.key i1)).data.size = PvRecOff.size.toNat := rsz
          simp only [Chain.acctOrEmpty, h, ByteArray.size_empty] at hz
          exact False.elim ((by decide : 0 ≠ PvRecOff.size.toNat) hz)
    have haE : c.acctOrEmpty (b.key i1) = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
    have haB : b.acct i1 = a := haE
    apply Bool.eq_iff_iff.mpr
    rw [liveReceiptB_iff, liveReceiptB_iff]
    refine ⟨fun ⟨a', ha', ho', hs', hm', hv'⟩ => ?_, fun ⟨a0, ha0, ho0, hs0, hm0, hv0⟩ => ?_⟩
    · cases Option.some.inj (rb1.lookup.symm.trans ha')
      exact ⟨a, ha, haB ▸ rb1.owner_eq.symm.trans ho', haB ▸ rb1.data_size_eq.symm.trans hs',
        haE ▸ hRMag.symm.trans hm', haE ▸ (hRPk PvRecOff.vault (by decide)).symm.trans hv'⟩
    · cases Option.some.inj (ha.symm.trans ha0)
      exact ⟨_, rb1.lookup, rb1.owner_eq.trans (haB.symm ▸ ho0), rb1.data_size_eq.trans (haB.symm ▸ hs0),
        hRMag.trans (haE.symm ▸ hm0), (hRPk PvRecOff.vault (by decide)).trans (haE.symm ▸ hv0)⟩
  refine ⟨htim, fun r hr => ?_, hlive1, hRPk PvRecOff.owner (by decide), hR64 PvRecOff.shares (by decide),
    hR64 PvRecOff.lastDepositSlot (by decide), fun off hfit => ?_⟩
  · by_cases hr0 : r = b.key i0
    · subst r
      have hnl : liveReceiptB vaultReceiptLayout p.program p.key (commitTx c metas signers t) (b.key i0) = false := by
        cases hl : liveReceiptB vaultReceiptLayout p.program p.key (commitTx c metas signers t) (b.key i0)
        · rfl
        · obtain ⟨_, ha, _, hsz, _⟩ := liveReceiptB_iff.mp hl
          cases Option.some.inj (rb0.lookup.symm.trans ha)
          exact False.elim ((by decide : PvOff.size.toNat ≠ PvRecOff.size.toNat) (vsz ▸ rb0.data_size_eq ▸ hsz))
      exact (vault_rights_zero_of_cond_false (c := commitTx c metas signers t) (r := b.key i0) hk
        (by simp only [hnl, Bool.false_and])) ▸ Nat.zero_le _
    · unfold rights
      rw [htim, receipt_eq_of_frame (p := p) (r := r) aframe (fun h => h.elim hr0 hr)]
      exact Nat.le_refl _
  · have hlim := rb1.span_valid.2
    rw [show i1.val = 1 from rfl, rsz] at hlim
    rw [rb1.data_eq, byteArrayReadU64_readByteArray t (b.dataPtr 1) _ _ (rsz ▸ hfit) (by omega), UInt64.ofNat_toNat]

end Percolator.Verify.AbstractSameSlotPoolVaultQueueHelper

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolVaultQueueHelper."
