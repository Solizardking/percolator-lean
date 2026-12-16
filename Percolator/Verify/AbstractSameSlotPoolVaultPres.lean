import Percolator.Verify.AbstractSameSlotPoolTrace

/-!
Generic same-slot timing and withdrawal-rights preservation lemmas for
`PercolatorVault` compiled steps: `TakeoverAccountEq` readback, one-byte
external CPIs, original-slot `TakeoverCalls` with counter suffix, and single
original-slot CPI calls for Issue #138.
-/

namespace Percolator.Verify.AbstractSameSlotPoolVaultPres

open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault
open Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open Percolator.Verify.AbstractSameSlotPoolTypes
open Percolator.Verify.AbstractSameSlotPoolTrace

theorem vault_rights_zero_of_cond_false {p : Pool} {c : Chain} {r : Pubkey}
    (hk : p.kind = .vault)
    (hf : (liveReceiptB vaultReceiptLayout p.program p.key c r &&
      (byteArrayReadPubkey (c.acctOrEmpty r).data PvRecOff.owner.toNat == p.owner)) = false) :
    rights p c r = 0 := by
  simp only [rights, receipt, hk, hf, Bool.false_eq_true, ite_false, eligible_zero_clock]

theorem vault_live_of_ledger {p : Pool} {c : Chain}
    (hk : p.kind = .vault) (inv : PoolLedger p c) :
    ∃ keys dead, VaultShareLedgerInv p.program p.key keys dead c := by
  unfold PoolLedger at inv
  simpa only [hk] using inv

/-- Preserved non-zero-magic owned accounts (modulo takeover counters) plus zero-magic/non-receipt
newly assigned accounts preserve both vault timing and every receipt's withdrawal rights. -/
theorem vault_same_slot_of_takeover_eq {p : Pool} {c post : Chain}
    (hk : p.kind = .vault) (hslot : post.slot = c.slot) (inv : PoolLedger p c)
    (owned : ∀ k a, c.accts k = some a → a.owner = p.program → byteArrayReadU32 a.data 0 ≠ 0 →
      ∃ b, post.accts k = some b ∧ TakeoverAccountEq a b)
    (assigned : ∀ k b, post.accts k = some b → b.owner = p.program →
      (∃ a, c.accts k = some a ∧ a.owner = p.program ∧ TakeoverAccountEq a b) ∨
        byteArrayReadU32 b.data 0 = 0 ∨ b.data.size ≠ PvRecOff.size.toNat) :
    timing p post = timing p c ∧ (∀ r, rights p post r ≤ rights p c r) := by
  obtain ⟨keys, dead, invLed⟩ := vault_live_of_ledger hk inv
  obtain ⟨va, hva, hvaOwn, hvaSz, hvaMag⟩ := invLed.vaultLive
  obtain ⟨vb, hvb, heqV⟩ := owned p.key va hva hvaOwn
    fun h => absurd (h.symm.trans hvaMag) (by decide)
  have htim : timing p post = timing p c := by
    unfold timing
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hva, AgaveAuto.acctOrEmpty_eq_of_lookup hvb]
    simp only [hk, heqV.word PvOff.lockupSlots.toNat (hvaSz ▸ by decide) (by decide),
      heqV.word PvOff.withdrawDelaySlots.toNat (hvaSz ▸ by decide) (by decide)]
  refine ⟨htim, ?_⟩
  intro r
  cases hl : liveReceiptB vaultReceiptLayout p.program p.key post r
  · rw [vault_rights_zero_of_not_live hk hl]
    exact Nat.zero_le _
  · obtain ⟨b, hb, hbOwn, hbSz, hbMag, -⟩ := liveReceiptB_iff.mp hl
    rcases assigned r b hb hbOwn with ⟨a, ha, haOwn, heqR⟩ | hzero | hnsz
    · have hrec : receipt p post r = receipt p c r := by
        unfold receipt liveReceiptB Chain.acctOrEmpty
        simp only [hk, ha, hb, heqR.owner, heqR.receipt_data (heqR.size.symm.trans hbSz)]
      unfold rights
      rw [htim, hslot, hrec]
      exact Nat.le_refl _
    · exact absurd (hzero.symm.trans hbMag) (by decide)
    · exact False.elim (hnsz hbSz)

theorem vault_same_slot_of_external_slot {p : Pool} {changed : Pubkey} {c post : Chain}
    (hk : p.kind = .vault) (hslot : post.slot = c.slot) (inv : PoolLedger p c)
    (frame : AgaveAuto.AccountFrame c post (fun k => k = changed))
    (foreign : (c.acctOrEmpty changed).owner ≠ p.program)
    (assigned : ∀ a, post.accts changed = some a → a.owner = p.program →
      byteArrayReadU32 a.data 0 = 0) :
    timing p post = timing p c ∧ (∀ r, rights p post r ≤ rights p c r) := by
  obtain ⟨keys, dead, invLed⟩ := vault_live_of_ledger hk inv
  obtain ⟨va, hva, hvaOwn, -, -⟩ := invLed.vaultLive
  have htim := timing_eq_of_frame (p := p) frame fun eq =>
    foreign (AgaveAuto.acctOrEmpty_eq_of_lookup (eq ▸ hva) ▸ hvaOwn)
  refine ⟨htim, fun r => ?_⟩
  by_cases eq : r = changed
  · subst eq
    rw [vault_rights_zero_of_not_live hk (Bool.eq_false_iff.mpr fun hl => ?_)]
    · exact Nat.zero_le _
    · obtain ⟨b, hb, hbOwn, -, hbMag, -⟩ := liveReceiptB_iff.mp hl
      exact absurd ((assigned b hb hbOwn).symm.trans hbMag) (by decide)
  · unfold rights
    rw [htim, hslot, receipt_eq_of_frame frame eq]
    exact Nat.le_refl _

/-- Commit a stack-only preamble and one external writable 1-byte CPI account while preserving
both vault timing and withdrawal rights. -/
theorem vault_same_slot_of_one_byte_cpi {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix p.program n) (j : Fin n)
    {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo}
    (hk : p.kind = .vault) (inv : PoolLedger p c)
    (nd : b.nonDup j = true) (prep : MemStackOr b.sPre s (fun _ => False))
    (env : CpiAgaveStrict p.program s.cpiHandler)
    (run : CpiStep call 0 s t) (short : (call.inv s).dataLen = 1)
    (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (only : ∀ other ∈ (call.inv s).infos,
      cpiMetaAllowsWrite s.mem (call.inv s) other = true → other = info)
    (scratch : (info.infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat)
    (ownerPtr : info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val))
    (lamportsPtr : info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset)
    (dataPtr : info.dataPtr = b.dataPtr j.val)
    (dataLen : info.dataLen = UInt64.ofNat (b.acct j).data.size)
    (foreign : (b.acct j).owner ≠ p.program) :
    timing p (commitTx c metas signers t) = timing p c ∧
      (∀ r, rights p (commitTx c metas signers t) r ≤ rights p c r) := by
  have callFrame := cpi_preserves_other_slots b [j.val] run fun other mem wr => by
    obtain rfl := only other mem wr
    exact ⟨j, List.mem_cons_self, nd, scratch, ownerPtr, lamportsPtr, dataPtr, dataLen⟩
  have frame : MemStackOr b.sPre t (b.inDirtySlots [j.val]) :=
    (prep.trans callFrame.2.2.2.2.1).weaken (fun _ h => h.elim False.elim id)
  have accounts : AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => k = b.key j) :=
    AgaveAuto.accountFrame_of_avoid b.hB rfl frame (AgaveAuto.SlotsAvoid.of_dirtySlots fun i hi =>
      congrArg b.key (Fin.ext (by simpa only [List.mem_singleton] using hi)))
  have ok := CpiInvokeAuto.signedCall_of_run run
  have canonical := vault_one_byte_cpi_external env short ok.success
  exact vault_same_slot_of_external_slot hk rfl inv accounts foreign fun a lookup owner =>
    external_cpi_commit_zero_shared b j env ok canonical.2 canonical.1 nd member writable owned
      ownerPtr lamportsPtr dataPtr dataLen
      (b.hdr_unchanged_of_inDirtyDataSlots (dirty := []) (prep.weaken (fun _ h => h.elim)) nd)
      foreign lookup owner

private theorem commit_cases {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix) (key : Pubkey) :
    (∀ s, (commitTx c metas signers s).accts key = c.accts key) ∨
      ∃ i : OriginalSlotIndex (txAccSpecs c metas signers), ∀ s,
        (commitTx c metas signers s).accts key = some (readChainAcctFromSlot s key
          ((txSlotLayout c metas signers ix progId hCpi bounds).slotPtr i)
          (c.acctOrEmpty key).executable) := by
  by_cases writable : metaIsWritable metas key = true
  · obtain ⟨j, hj, keyEq, nd, -⟩ :=
      commitTx_writable_slot c metas signers (serializeTx c metas signers ix progId) writable
    exact Or.inr ⟨⟨⟨j, by simpa only [txAccSpecs_length] using hj⟩, nd⟩,
      fun s => commitTx_writable_at_slot c metas signers s writable hj keyEq nd⟩
  · exact Or.inl fun s => commitTx_readOnly_eq c metas signers s (Bool.eq_false_iff.mpr writable)

/-- Committing the unchanged entry serialization preserves vault timing and withdrawal rights. -/
theorem vault_same_slot_of_entry_commit {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix) :
    timing p (commitTx c metas signers (serializeTxWithCpi c metas signers ix p.program hCpi)) =
        timing p c ∧
      (∀ r, rights p
        (commitTx c metas signers (serializeTxWithCpi c metas signers ix p.program hCpi)) r =
        rights p c r) := by
  have frame : AgaveAuto.AccountFrame c
      (commitTx c metas signers (serializeTxWithCpi c metas signers ix p.program hCpi))
      (fun _ => False) :=
    AgaveAuto.accountFrame_of_avoid (pid := p.program) bounds rfl (W := fun _ => False)
      (fun _ _ => rfl) fun _ _ _ _ _ _ => id
  have htim := timing_eq_of_frame (p := p) frame id
  refine ⟨htim, fun r => ?_⟩
  have hrec := receipt_eq_of_frame (p := p) (r := r) frame id
  unfold rights
  rw [htim, hrec]
  rfl

/-- Bridge `commitTx c metas signers s` to `commitTx c metas signers t` given slot-level
`TakeoverAccountEq` on `p.program`-owned slots and zero magic on newly assigned slots. -/
theorem vault_same_slot_of_slot_bridge {p : Pool} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {s t : SvmState} (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix)
    (inv : PoolLedger p (commitTx c metas signers s))
    (ownedSlot : ∀ (i : OriginalSlotIndex (txAccSpecs c metas signers)) (key : Pubkey)
      (exec : Bool),
      readPubkey s ((txSlotLayout c metas signers ix p.program hCpi bounds).ownerPtr i) = p.program →
      TakeoverAccountEq
        (readChainAcctFromSlot s key
          ((txSlotLayout c metas signers ix p.program hCpi bounds).slotPtr i) exec)
        (readChainAcctFromSlot t key
          ((txSlotLayout c metas signers ix p.program hCpi bounds).slotPtr i) exec))
    (assignedSlot : ∀ (i : OriginalSlotIndex (txAccSpecs c metas signers)) (key : Pubkey)
      (exec : Bool),
      readPubkey s ((txSlotLayout c metas signers ix p.program hCpi bounds).ownerPtr i) ≠ p.program →
      readPubkey t ((txSlotLayout c metas signers ix p.program hCpi bounds).ownerPtr i) = p.program →
      byteArrayReadU32 (readChainAcctFromSlot t key
        ((txSlotLayout c metas signers ix p.program hCpi bounds).slotPtr i) exec).data 0 = 0) :
    timing p (commitTx c metas signers t) = timing p (commitTx c metas signers s) ∧
      (∀ r, rights p (commitTx c metas signers t) r ≤ rights p (commitTx c metas signers s) r) := by
  apply vault_same_slot_of_takeover_eq (c := commitTx c metas signers s)
    (post := commitTx c metas signers t) hk rfl inv
  · intro key a old owner _
    rcases commit_cases (progId := p.program) (hCpi := hCpi) bounds key with ro | ⟨i, hi⟩
    · exact ⟨a, (ro t).trans ((ro s).symm.trans old), TakeoverAccountEq.of_data rfl rfl⟩
    · obtain rfl := Option.some.inj ((hi s).symm.trans old)
      exact ⟨_, hi t, ownedSlot i key _ owner⟩
  · intro key b post owner
    rcases commit_cases (progId := p.program) (hCpi := hCpi) bounds key with ro | ⟨i, hi⟩
    · exact Or.inl ⟨b, (ro s).trans ((ro t).symm.trans post), owner,
        TakeoverAccountEq.of_data rfl rfl⟩
    · obtain rfl := Option.some.inj ((hi t).symm.trans post)
      by_cases initial : readPubkey s
          ((txSlotLayout c metas signers ix p.program hCpi bounds).ownerPtr i) = p.program
      · exact Or.inl ⟨_, hi s, initial, ownedSlot i key _ initial⟩
      · exact Or.inr (Or.inl (assignedSlot i key _ initial owner))

/-- Shared mid-to-post CPI invariance bridge for `PercolatorVault` Deposit and Withdraw. -/
theorem vault_mid_to_post {p : Pool} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {u t : SvmState} (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix)
    (hMidPool : ∃ v, (commitTx c metas signers u).accts p.key = some v ∧ v.owner = p.program)
    (hOwned : ∀ (i : OriginalSlotIndex (txAccSpecs c metas signers)) (key : Pubkey) (exec : Bool),
      readPubkey u ((txSlotLayout c metas signers ix p.program hCpi bounds).ownerPtr i) =
        p.program →
      (readChainAcctFromSlot t key
        ((txSlotLayout c metas signers ix p.program hCpi bounds).slotPtr i) exec).owner =
        (readChainAcctFromSlot u key
          ((txSlotLayout c metas signers ix p.program hCpi bounds).slotPtr i) exec).owner ∧
      (readChainAcctFromSlot t key
        ((txSlotLayout c metas signers ix p.program hCpi bounds).slotPtr i) exec).data =
        (readChainAcctFromSlot u key
          ((txSlotLayout c metas signers ix p.program hCpi bounds).slotPtr i) exec).data)
    (hAssigned : ∀ (i : OriginalSlotIndex (txAccSpecs c metas signers)) (key : Pubkey) (exec : Bool),
      readPubkey u ((txSlotLayout c metas signers ix p.program hCpi bounds).ownerPtr i) ≠
        p.program →
      readPubkey t ((txSlotLayout c metas signers ix p.program hCpi bounds).ownerPtr i) =
        p.program →
      byteArrayReadU32 (readChainAcctFromSlot t key
        ((txSlotLayout c metas signers ix p.program hCpi bounds).slotPtr i) exec).data 0 = 0) :
    timing p (commitTx c metas signers t) = timing p (commitTx c metas signers u) ∧
      ∀ r, rights p (commitTx c metas signers t) r ≤
        rights p (commitTx c metas signers u) r := by
  have hTim : timing p (commitTx c metas signers t) = timing p (commitTx c metas signers u) := by
    obtain ⟨am, ham, hown⟩ := hMidPool
    rcases commit_cases (progId := p.program) (hCpi := hCpi) bounds p.key with ro | ⟨i, hi⟩
    · exact timing_eq_of_acct_eq ((ro t).trans (ro u).symm)
    · obtain rfl := Option.some.inj ((hi u).symm.trans ham)
      unfold timing Chain.acctOrEmpty
      simp only [hk, hi t, hi u, (hOwned i p.key _ hown).2]
  refine ⟨hTim, fun r => ?_⟩
  have keep : receipt p (commitTx c metas signers t) r = receipt p (commitTx c metas signers u) r →
      rights p (commitTx c metas signers t) r ≤ rights p (commitTx c metas signers u) r := by
    intro hrec
    unfold rights
    rw [hTim, hrec]
    exact Nat.le_refl _
  rcases commit_cases (progId := p.program) (hCpi := hCpi) bounds r with ro | ⟨i, hi⟩
  · exact keep (receipt_eq_of_acct_eq ((ro t).trans (ro u).symm))
  · by_cases hOwnS : readPubkey u
        ((txSlotLayout c metas signers ix p.program hCpi bounds).ownerPtr i) = p.program
    · apply keep
      unfold receipt liveReceiptB Chain.acctOrEmpty
      simp only [hk, hi t, hi u, (hOwned i r _ hOwnS).1, (hOwned i r _ hOwnS).2]
    · rw [vault_rights_zero_of_not_live hk (Bool.eq_false_iff.mpr fun hl => ?_)]
      · exact Nat.zero_le _
      · obtain ⟨b, hb, hbOwn, -, hbMag, -⟩ := liveReceiptB_iff.mp hl
        obtain rfl := Option.some.inj ((hi t).symm.trans hb)
        exact absurd ((hAssigned i r _ hOwnS hbOwn).symm.trans hbMag) (by decide)

end Percolator.Verify.AbstractSameSlotPoolVaultPres

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolVaultPres."
