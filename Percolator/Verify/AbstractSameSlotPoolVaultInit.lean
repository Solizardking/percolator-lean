import Percolator.Verify.AbstractSameSlotPoolVaultInitSplit

/-!
Same-slot timing and withdrawal-rights preservation for `PercolatorVault`
Op 0 (`InitVault`).
-/

namespace Percolator.Verify.AbstractSameSlotPoolVaultInit

open LeanSVM LeanSVM.Verify LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultTakeover Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open Percolator.Verify.AbstractSameSlotPoolTypes Percolator.Verify.AbstractSameSlotPoolTrace
open Percolator.Verify.AbstractSameSlotPoolVaultPres Percolator.Verify.AbstractSameSlotPoolVaultInitSplit

theorem vault_init_step {p : Pool} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {t : SvmState} (hk : p.kind = .vault)
    (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict p.program (txSlotLayout c metas signers ix p.program hCpi bounds) hCpi)
    (inv : PoolLedger p c)
    (run : handleInitVault ACC_MEM_LO (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () t) :
    timing p (commitTx c metas signers t) = timing p c ∧
      (∀ r, rights p (commitTx c metas signers t) r ≤ rights p c r) := by
  let pre := serializeTxWithCpi c metas signers ix p.program hCpi
  let L := txSlotLayout c metas signers ix p.program hCpi bounds
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, s, parsed, vlen, zero, count, fill, cpi⟩ := init_split run
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix p.program hCpi bounds
  obtain ⟨_, cnt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl,
    nd0, nd1, nd2, nd3, nd4, nd5, nd6, nd7⟩ := valid.parseStrict8_ok parsed
  let b : TxSlotBundle c metas signers ix p.program 8 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using cnt
    hNonDup := fun i _ => match i with
      | ⟨0, _⟩ => nd0 | ⟨1, _⟩ => nd1 | ⟨2, _⟩ => nd2 | ⟨3, _⟩ => nd3
      | ⟨4, _⟩ => nd4 | ⟨5, _⟩ => nd5 | ⟨6, _⟩ => nd6 | ⟨7, _⟩ => nd7 }
  have nd : ∀ i : Fin 8, b.nonDup i = true := fun _ => rfl
  let idx (j : Fin 8) : OriginalSlotIndex (txAccSpecs c metas signers) :=
    ⟨⟨j.val, (txAccSpecs_length c metas signers) ▸ Nat.lt_of_lt_of_le j.isLt b.hLen⟩, b.hNonDup j (nd j)⟩
  have len0 : b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size := by
    simpa only [serializeTxWithCpi_readU64, TxSlotBundle.sPre, TxSlotBundle.slotPtr, TxSlotBundle.specs] using vlen
  have vspan : SpanValid (b.dataPtr 0) PvOff.size := b.slot_dataSpanValid_of_eq (nd 0) len0
  obtain ⟨fillFrame, spS, hdlS, lnkS⟩ := init_fill_frame vspan count fill
  have win (j : Fin 8) : AccWindow (b.slotPtr j.val) := by
    change AccWindow (L.slotPtr (idx j))
    have := L.fits (idx j)
    exact ⟨L.above (idx j), by omega⟩
  obtain ⟨buf, u, wire, ok, scratch⟩ := vault_init_wire
    (by
      rw [spS]
      exact (by decide : 337 ≤ STACK_MEM_HI.toNat))
    (spS ▸ Nat.le_refl _) (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      all_goals first | exact win 2 | exact win 3 | exact win 4) cpi
  let call : CpiCallArgs := ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩
  have stackPrep : MemStackOr s u (fun _ => False) := fun x hx =>
    wire.above x (by have hsp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat := spS ▸ Nat.le_refl _
                     have := Nat.le_of_not_gt (fun h => hx (Or.inl h))
                     omega)
  have envU : CpiAgaveTxStrict p.program L u.cpiHandler := scratch.handler ▸ hdlS ▸ env
  have direct : cpiModeOf u (call.inv u) = .direct := by
    have hlnk : u.linkedCalleeProgs = [] := by
      rw [← (takeover_call_config ok.run).2.1, (init_cpi_config _ _ _ _ _ _ s () t cpi).2, lnkS]
      rfl
    simp only [cpiModeOf, hlnk, List.contains_nil, Bool.false_eq_true, ite_false]
  have step : OriginalSlotCall L call u t := originalSlot_call_of_wire wire (fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    all_goals first | exact ⟨idx 2, rfl⟩ | exact ⟨idx 3, rfl⟩ | exact ⟨idx 4, rfl⟩) ok direct envU.2
  have capPre : L.Capacity pre := txSlotLayout_capacity c metas signers ix p.program hCpi bounds
  have fillClean : ∀ i x, L.inWindow i x → (i = idx 0 → ¬ inSpan (b.dataPtr 0) PvOff.size x) →
      s.mem x = pre.mem x := fun i x hx hout => by
    apply fillFrame x
    rintro (hstk | hdat)
    · exact Nat.not_lt_of_ge (Nat.le_trans (L.above i) hx.1) hstk
    · by_cases hi : i = idx 0
      · exact hout hi hdat
      · have hdp : (b.dataPtr 0).toNat = (L.slotPtr (idx 0)).toNat + 88 := L.dataPtr_toNat (idx 0)
        unfold inSpan at hdat
        change (b.dataPtr 0).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr 0).toNat + 304 at hdat
        exact L.window_disjoint (Ne.symm hi) ⟨by omega, by
          unfold OriginalSlotLayout.capacity
          omega⟩ hx
  have hdrS (i : OriginalSlotIndex (txAccSpecs c metas signers)) :
      s.readU64 (L.lamportsPtr i + 8) = pre.readU64 (L.lamportsPtr i + 8) ∧
      readPubkey s (L.ownerPtr i) = readPubkey pre (L.ownerPtr i) := by
    have hfits := L.fits i
    have hdp0 : (b.dataPtr 0).toNat = (L.slotPtr (idx 0)).toNat + 88 := L.dataPtr_toNat (idx 0)
    have hlenPtr := L.lengthPtr_toNat i
    have hownPtr := L.ownerPtr_toNat i
    have hhdr (p : Ptr) (w : Nat) (lo : (L.slotPtr i).toNat ≤ p.toNat)
        (hi : p.toNat + w ≤ (L.slotPtr i).toNat + 88) :
        ∀ x, inSpanNat p w x → s.mem x = pre.mem x := fun x hx => by
      unfold inSpanNat at hx
      exact fillClean i x ⟨by omega, by
        unfold OriginalSlotLayout.capacity
        omega⟩ fun hi0 hit => by
        subst i
        unfold inSpan at hit
        change (b.dataPtr 0).toNat ≤ x.toNat ∧ _ at hit
        omega
    refine ⟨readU64_eq_of_memEqRange (by omega) (fun x hx => hhdr _ 8 (by omega) (by omega) x hx),
      readPubkey_eq_of_memEqRange (by omega) (fun x hx => hhdr _ 32 (by omega) (by omega) x hx)⟩
  have capS : L.Capacity s := fun i => (congrArg UInt64.toNat (hdrS i).1).symm ▸ capPre i
  have capU : L.Capacity u := originalSlot_capacity_of_stack_frame stackPrep capS
  have hentry := vault_same_slot_of_entry_commit (p := p) (hCpi := hCpi) bounds
  obtain ⟨keys, dead, invLed⟩ := vault_live_of_ledger hk inv
  have entryInv : PoolLedger p (commitTx c metas signers pre) := by
    unfold PoolLedger
    simp only [hk]
    exact ⟨keys, dead, takeover_entry_commit_preserves bounds invLed⟩
  have hzero0 (k : Pubkey) (exec : Bool) :
      byteArrayReadU32 (readChainAcctFromSlot pre k (L.slotPtr (idx 0)) exec).data 0 = 0 := by
    have hszPre : (pre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset)).toNat = PvOff.size.toNat :=
      congrArg UInt64.toNat vlen
    change byteArrayReadU32 (readByteArray pre (b.dataPtr 0)
      (pre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset)).toNat) 0 = 0
    rw [hszPre, byteArrayReadU32_readByteArray pre (b.dataPtr 0) PvOff.size.toNat 0 (by decide)
      (by
        have := vspan.2
        omega)]
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, pre, TxSlotBundle.dataPtr,
      TxSlotBundle.slotPtr, TxSlotBundle.specs] using zero
  have hbridge : timing p (commitTx c metas signers t) = timing p (commitTx c metas signers pre) ∧
      (∀ r, rights p (commitTx c metas signers t) r ≤ rights p (commitTx c metas signers pre) r) := by
    apply vault_same_slot_of_takeover_eq (c := commitTx c metas signers pre)
      (post := commitTx c metas signers t) hk rfl entryInv
    · intro key a old owner hmag
      by_cases wr : metaIsWritable metas key = true
      · obtain ⟨j, hj, keyEq, ndj, lookup⟩ := commitTx_writable_slot c metas signers pre wr
        let i : OriginalSlotIndex (txAccSpecs c metas signers) :=
          ⟨⟨j, by simpa only [txAccSpecs_length] using hj⟩, ndj⟩
        have same : readChainAcctFromSlot pre key (L.slotPtr i) (c.acctOrEmpty key).executable =
            a := Option.some.inj (lookup.symm.trans old)
        have hne0 : i ≠ idx 0 := fun hi => hmag (same ▸ hi ▸ hzero0 key (c.acctOrEmpty key).executable)
        have hkeepS := same ▸ originalSlot_protected_readback i key (c.acctOrEmpty key).executable capPre
          (fun x hx _ => fillClean i x hx (fun h0 => False.elim (hne0 h0)))
        have hkeepU := takeover_stack_readback i key (c.acctOrEmpty key).executable capS stackPrep
        have hkeepT := takeover_one_cpi_owned_readback i key (c.acctOrEmpty key).executable
          envU.1 step capU (hkeepU.1.trans (hkeepS.1.trans owner))
        exact ⟨_, commitTx_writable_at_slot c metas signers t wr hj keyEq ndj,
          TakeoverAccountEq.of_data (hkeepT.1.trans (hkeepU.1.trans hkeepS.1))
            (hkeepT.2.trans (hkeepU.2.trans hkeepS.2))⟩
      · have ro := Bool.eq_false_iff.mpr wr
        rw [commitTx_readOnly_eq c metas signers pre ro] at old
        exact ⟨a, (commitTx_readOnly_eq c metas signers t ro).trans old, TakeoverAccountEq.of_data rfl rfl⟩
    · intro key bpost post owner
      by_cases wr : metaIsWritable metas key = true
      · obtain ⟨j, hj, keyEq, ndj, lookup⟩ := commitTx_writable_slot c metas signers t wr
        let i : OriginalSlotIndex (txAccSpecs c metas signers) :=
          ⟨⟨j, by simpa only [txAccSpecs_length] using hj⟩, ndj⟩
        have same : readChainAcctFromSlot t key (L.slotPtr i) (c.acctOrEmpty key).executable =
            bpost := Option.some.inj (lookup.symm.trans post)
        have notOwn (i : OriginalSlotIndex (txAccSpecs c metas signers))
            (hsame : readChainAcctFromSlot t key (L.slotPtr i) (c.acctOrEmpty key).executable = bpost)
            (hown : readPubkey pre (L.ownerPtr i) ≠ p.program) : byteArrayReadU32 bpost.data 0 = 0 := by
          have hkeepU := takeover_stack_readback i key (c.acctOrEmpty key).executable capS stackPrep
          have hz := takeover_one_cpi_assigned_zero i key (c.acctOrEmpty key).executable envU.1 step capU
            (default_one_byte_rejects wire.dataLen) (fun h => hown ((hdrS i).2.symm.trans (hkeepU.1.symm.trans h)))
            (by change (readChainAcctFromSlot t key (L.slotPtr i) (c.acctOrEmpty key).executable).owner = p.program
                rw [hsame, owner])
          rwa [hsame] at hz
        by_cases hi : i = idx 0
        · rw [hi] at same
          by_cases hown0 : readPubkey pre (L.ownerPtr (idx 0)) = p.program
          · right
            right
            have hkeepU := takeover_stack_readback (idx 0) key (c.acctOrEmpty key).executable capS stackPrep
            have hkeepT := takeover_one_cpi_owned_readback (idx 0) key (c.acctOrEmpty key).executable envU.1 step capU
              (hkeepU.1.trans ((hdrS (idx 0)).2.trans hown0))
            rw [← same, hkeepT.2, hkeepU.2, readChainAcctFromSlot_size]
            have hlenS : s.readU64 (L.slotPtr (idx 0) + ABI.accDataLenOffset) = PvOff.size := by
              have hl := (hdrS (idx 0)).1
              change s.readU64 (L.slotPtr (idx 0) + ABI.accLamportsOffset + 8) =
                pre.readU64 (L.slotPtr (idx 0) + ABI.accLamportsOffset + 8) at hl
              rw [u64_add_assoc, show ABI.accLamportsOffset + 8 = ABI.accDataLenOffset from rfl] at hl
              exact hl.trans vlen
            rw [hlenS]
            decide
          · exact Or.inr (Or.inl (notOwn (idx 0) same hown0))
        · by_cases hown : readPubkey pre (L.ownerPtr i) = p.program
          · left
            have hkeepS := originalSlot_protected_readback i key (c.acctOrEmpty key).executable
              capPre (fun x hx _ => fillClean i x hx (fun h0 => False.elim (hi h0)))
            have hkeepU := takeover_stack_readback i key (c.acctOrEmpty key).executable capS stackPrep
            have hkeepT := takeover_one_cpi_owned_readback i key (c.acctOrEmpty key).executable envU.1 step capU
              (hkeepU.1.trans (hkeepS.1.trans hown))
            refine ⟨_, commitTx_writable_at_slot c metas signers pre wr hj keyEq ndj, hown, ?_⟩
            rw [← same]
            exact TakeoverAccountEq.of_data (hkeepT.1.trans (hkeepU.1.trans hkeepS.1))
              (hkeepT.2.trans (hkeepU.2.trans hkeepS.2))
          · exact Or.inr (Or.inl (notOwn i same hown))
      · have ro := Bool.eq_false_iff.mpr wr
        rw [commitTx_readOnly_eq c metas signers t ro] at post
        exact Or.inl ⟨bpost, (commitTx_readOnly_eq c metas signers pre ro).trans post, owner,
          TakeoverAccountEq.of_data rfl rfl⟩
  exact ⟨hbridge.1.trans hentry.1, fun r => Nat.le_trans (hbridge.2 r) (Nat.le_of_eq (hentry.2 r))⟩

end Percolator.Verify.AbstractSameSlotPoolVaultInit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolVaultInit."
