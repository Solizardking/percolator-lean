import Percolator.Verify.AbstractShareLedgerVaultA
namespace Percolator.Verify.AbstractShareLedgerVault
open LeanSVM LeanSVM.Verify Percolator LeanSVM.Verify.WireAuto.CpiBufAuto Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
/-- Committed account observations shared by request and cancellation. -/
structure VaultQueueEffect (progId : Pubkey) (c c' : Chain) where
  vault : Pubkey
  receipt : Pubkey
  beforeVault : ChainAcct
  afterVault : ChainAcct
  beforeRec : ChainAcct
  afterRec : ChainAcct
  oldVault : c.accts vault = some beforeVault
  newVault : c'.accts vault = some afterVault
  oldRec : c.accts receipt = some beforeRec
  newRec : c'.accts receipt = some afterRec
  vaultOwner : beforeVault.owner = progId
  vaultSize : beforeVault.data.size = PvOff.size.toNat
  vaultMagic : byteArrayReadU32 beforeVault.data 0 = MAGIC_PVAULT
  vaultOwnerEq : afterVault.owner = beforeVault.owner
  vaultSizeEq : afterVault.data.size = beforeVault.data.size
  vaultMagicEq : byteArrayReadU32 afterVault.data 0 = byteArrayReadU32 beforeVault.data 0
  totalEq : byteArrayReadU64 afterVault.data PvOff.totalShares.toNat =
    byteArrayReadU64 beforeVault.data PvOff.totalShares.toNat
  recOwner : beforeRec.owner = progId
  recSize : beforeRec.data.size = PvRecOff.size.toNat
  recMagic : byteArrayReadU32 beforeRec.data 0 = MAGIC_PVREC
  recBinding : byteArrayReadPubkey beforeRec.data PvRecOff.vault.toNat = vault
  recOwnerEq : afterRec.owner = beforeRec.owner
  recSizeEq : afterRec.data.size = beforeRec.data.size
  recMagicEq : byteArrayReadU32 afterRec.data 0 = byteArrayReadU32 beforeRec.data 0
  recBindingEq : byteArrayReadPubkey afterRec.data PvRecOff.vault.toNat =
    byteArrayReadPubkey beforeRec.data PvRecOff.vault.toNat
  sharesEq : byteArrayReadU64 afterRec.data PvRecOff.shares.toNat =
    byteArrayReadU64 beforeRec.data PvRecOff.shares.toNat
  pendingBound : (byteArrayReadU64 afterRec.data PvRecOff.pendingWithdrawShares.toNat).toNat ≤
    (byteArrayReadU64 beforeRec.data PvRecOff.shares.toNat).toNat
  aggregate : (byteArrayReadU64 afterVault.data PvOff.totalPendingShares.toNat).toNat +
    (byteArrayReadU64 beforeRec.data PvRecOff.pendingWithdrawShares.toNat).toNat =
    (byteArrayReadU64 beforeVault.data PvOff.totalPendingShares.toNat).toNat +
    (byteArrayReadU64 afterRec.data PvRecOff.pendingWithdrawShares.toNat).toNat
  frame : AgaveAuto.AccountFrame c c' (fun k => k = vault ∨ k = receipt)
/-- A committed queue update preserves every vault ledger, including unrelated vaults. -/
theorem VaultQueueEffect.preserves {progId vault : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (effect : VaultQueueEffect progId c c') (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead c' := by
  have beforeLive : isLiveVault progId c effect.vault :=
    ⟨effect.beforeVault, effect.oldVault, effect.vaultOwner, effect.vaultSize, effect.vaultMagic⟩
  have afterLive : isLiveVault progId c' effect.vault :=
    ⟨effect.afterVault, effect.newVault, effect.vaultOwnerEq.trans effect.vaultOwner,
      effect.vaultSizeEq.trans effect.vaultSize, effect.vaultMagicEq.trans effect.vaultMagic⟩
  have beforeRec : VaultRecBound progId effect.vault c effect.receipt :=
    ⟨effect.beforeRec, effect.oldRec, effect.recOwner, effect.recSize, effect.recMagic, effect.recBinding⟩
  have equiv (k : Pubkey) : VaultRecBound progId vault c' k ↔ VaultRecBound progId vault c k := by
    by_cases atVault : k = effect.vault
    · exact atVault ▸ iff_of_false (fun h => afterLive.ne_receipt h rfl) (fun h => beforeLive.ne_receipt h rfl)
    by_cases atRec : k = effect.receipt
    · exact atRec ▸ ⟨fun ⟨_, ha, _, _, _, binding⟩ => by
          cases Option.some.inj (effect.newRec.symm.trans ha)
          exact ⟨effect.beforeRec, effect.oldRec, effect.recOwner, effect.recSize, effect.recMagic,
            effect.recBindingEq.symm.trans binding⟩,
        fun ⟨_, ha, _, _, _, binding⟩ => by
          cases Option.some.inj (effect.oldRec.symm.trans ha)
          exact ⟨effect.afterRec, effect.newRec, effect.recOwnerEq.trans effect.recOwner,
            effect.recSizeEq.trans effect.recSize, effect.recMagicEq.trans effect.recMagic,
            effect.recBindingEq.trans binding⟩⟩
    · exact clean_vault_receipt_iff effect.frame (not_or.mpr ⟨atVault, atRec⟩)
  have cleanData (k : Pubkey) (member : k ∈ keys) (clean : k ≠ effect.receipt) :
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    obtain ⟨a, ha, _, _, _, _⟩ := inv.receipts.sound k member
    obtain ⟨b, hb, _, data, _⟩ := effect.frame.present k a
      (not_or.mpr ⟨fun eq => (beforeLive.ne_receipt (inv.receipts.sound k member)) eq.symm, clean⟩) ha
    exact vault_dataEq ha hb data
  have oe {x k} := @AgaveAuto.acctOrEmpty_eq_of_lookup x k
  have shares (k : Pubkey) (member : k ∈ keys) : vaultSharesOf c' k = vaultSharesOf c k := by
    by_cases eq : k = effect.receipt
    · simpa only [eq, vaultSharesOf, oe effect.oldRec, oe effect.newRec] using congrArg UInt64.toNat effect.sharesEq
    · exact congrArg (fun d => (byteArrayReadU64 d PvRecOff.shares.toNat).toNat) (cleanData k member eq)
  by_cases same : vault = effect.vault
  · subst vault
    exact vault_queue_ledger inv equiv afterLive
      (by simpa only [vaultTotalShares, oe effect.oldVault, oe effect.newVault] using
        congrArg UInt64.toNat effect.totalEq)
      shares (inv.receipts.complete effect.receipt beforeRec)
      (by simpa only [vaultPendingOf, vaultSharesOf, oe effect.oldRec, oe effect.newRec] using effect.pendingBound)
      (fun k hk cl => congrArg (fun d => (byteArrayReadU64 d PvRecOff.pendingWithdrawShares.toNat).toNat)
        (cleanData k hk cl))
      (by simpa only [vaultTotalPendingShares, vaultPendingOf, oe effect.oldRec, oe effect.newRec,
        oe effect.oldVault, oe effect.newVault] using effect.aggregate)
  · obtain ⟨a, ha, owner, size, magic⟩ := inv.vaultLive
    obtain ⟨b, hb, ho, hd, _⟩ := effect.frame.present vault a (not_or.mpr ⟨same, inv.vaultLive.ne_receipt beforeRec⟩) ha
    refine vault_ledger_of_data_eq equiv ⟨b, hb, ho.trans owner, hd ▸ size, hd ▸ magic⟩
      (vault_dataEq ha hb hd) (fun k member => cleanData k member fun eq => by
        obtain ⟨r, hr, _, _, _, binding⟩ := inv.receipts.sound effect.receipt (eq ▸ member)
        cases Option.some.inj (effect.oldRec.symm.trans hr)
        exact same (binding.symm.trans effect.recBinding)) inv
theorem vault_clock {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (run : (PercolatorVault.getClockSlot >>= f) s = .ok r t) :
    ∃ u, LeanSVM.getClockSlot s = .ok s.slot u ∧ SymExec.SymFrame (fun _ => False) s u ∧
      MathSpecs.StackStep s u 40 ∧ f s.slot u = .ok r t := by
  apply AgaveAuto.step_getClockSlot room
  obtain ⟨v, u, clock, tail⟩ := (bind_ok_iff ..).mp run
  refine (bind_ok_iff ..).mpr ⟨v, u, ?_, tail⟩
  unfold PercolatorVault.getClockSlot at clock
  unfold LeanSVM.getClockSlot LeanSVM.getClock
  simpa only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using clock
/-- Cancellation changes only the aggregate pending word and receipt queue, timers and rewards. -/
theorem vault_cancel_effect {input : Ptr} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (stackHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : handleCancelWithdrawVault input s = .ok () t) :
    ∃ (vault receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Input.parseStrict3 input PErr.aliasedAccounts s = .ok (vault, receipt, owner, ix, pid) s ∧
      s.readU8 (receipt + ABI.accIsWritableOffset) ≠ 0 ∧ accOwner s vault = readPubkey s pid ∧
      s.readU64 (vault + ABI.accDataLenOffset) = PvOff.size ∧ s.readU32 (vault.dataPtr + PvOff.magic) = MAGIC_PVAULT ∧
      accOwner s receipt = readPubkey s pid ∧ s.readU64 (receipt + ABI.accDataLenOffset) = PvRecOff.size ∧
      s.readU32 (receipt.dataPtr + PvRecOff.magic) = MAGIC_PVREC ∧
      readPubkey s (receipt.dataPtr + PvRecOff.vault) = readPubkey s vault.keyPtr ∧
      (SpanValid vault.dataPtr PvOff.size → SpanValid receipt.dataPtr PvRecOff.size →
        spansDisjoint vault.dataPtr PvOff.size receipt.dataPtr PvRecOff.size →
        STACK_MEM_HI.toNat ≤ (vault + ABI.accIsWritableOffset).toNat → s.readU8 (vault + ABI.accIsWritableOffset) ≠ 0 ∧
        MemStackOr s t (fun x => inSpan (vault.dataPtr + PvOff.totalPendingShares) 8 x ∨
          inSpan (receipt.dataPtr + PvRecOff.pendingWithdrawShares) 64 x) ∧
        t.readU64 (receipt.dataPtr + PvRecOff.pendingWithdrawShares) = 0 ∧
        (t.readU64 (vault.dataPtr + PvOff.totalPendingShares)).toNat +
          (s.readU64 (receipt.dataPtr + PvRecOff.pendingWithdrawShares)).toNat =
          (s.readU64 (vault.dataPtr + PvOff.totalPendingShares)).toNat) := by
  unfold handleCancelWithdrawVault at run
  svm_symexec run using [checkPvVault, vault_clock, accruePvReceipt]
  refine ⟨vault, receipt, owner, _, progId, hparse, hreq, hreq_2, hreq_3,
    hreq_4, hreq_5, hreq_6, hreq_7, hreq_8, fun _ _ _ _ => ?_⟩
  have wr : s₁.readU8 (vault + ABI.accIsWritableOffset) =
      s.readU8 (vault + ABI.accIsWritableOffset) := by svm_pres_close
  have st : t.readU64 (vault.dataPtr + PvOff.totalPendingShares) =
      s₁.readU64 (vault.dataPtr + PvOff.totalPendingShares) -
        s₁.readU64 (receipt.dataPtr + PvRecOff.pendingWithdrawShares) := by svm_pres_close
  have vr : s₁.readU64 (vault.dataPtr + PvOff.totalPendingShares) =
      s.readU64 (vault.dataPtr + PvOff.totalPendingShares) := by svm_pres_close
  have rr : s₁.readU64 (receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
      s.readU64 (receipt.dataPtr + PvRecOff.pendingWithdrawShares) := by svm_pres_close
  rw [vr, rr] at hsub
  refine ⟨wr ▸ hreq_10, by svm_pres_close, by svm_pres_close, ?_⟩
  rw [st, vr, rr, u64_sub_toNat_noWrap hsub]
  omega
theorem vault_queue_commit_of_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {n : Nat} {t : SvmState} (b : TxSlotBundle c metas signers ix progId (n + 3)) (nd : ∀ i, b.nonDup i = true)
    (rwritable : (serializeTxWithCpi c metas signers ix progId hCpi).readU8 (b.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0)
    (vowned : accOwner (serializeTxWithCpi c metas signers ix progId hCpi) (b.slotPtr 0) =
      readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) b.progIdPtr)
    (vlen : (serializeTxWithCpi c metas signers ix progId hCpi).readU64
      (b.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size)
    (vmagic : (serializeTxWithCpi c metas signers ix progId hCpi).readU32
      (AccountView.dataPtr (b.slotPtr 0) + PvOff.magic) = MAGIC_PVAULT)
    (rowned : accOwner (serializeTxWithCpi c metas signers ix progId hCpi) (b.slotPtr 1) =
      readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) b.progIdPtr)
    (rlen : (serializeTxWithCpi c metas signers ix progId hCpi).readU64
      (b.slotPtr 1 + ABI.accDataLenOffset) = PvRecOff.size)
    (rmagic : (serializeTxWithCpi c metas signers ix progId hCpi).readU32
      (AccountView.dataPtr (b.slotPtr 1) + PvRecOff.magic) = MAGIC_PVREC)
    (binding : readPubkey (serializeTxWithCpi c metas signers ix progId hCpi)
      (AccountView.dataPtr (b.slotPtr 1) + PvRecOff.vault) =
      accKey (serializeTxWithCpi c metas signers ix progId hCpi) (b.slotPtr 0))
    (body : SpanValid (b.dataPtr 0) PvOff.size → SpanValid (b.dataPtr 1) PvRecOff.size →
      spansDisjoint (b.dataPtr 0) PvOff.size (b.dataPtr 1) PvRecOff.size →
      STACK_MEM_HI.toNat ≤ (b.slotPtr 0 + ABI.accIsWritableOffset).toNat →
      (serializeTxWithCpi c metas signers ix progId hCpi).readU8 (b.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0 ∧
        MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) t
          (fun x => inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8 x ∨
            inSpan (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) 64 x) ∧
        (t.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat ≤
          ((serializeTxWithCpi c metas signers ix progId hCpi).readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat ∧
        (t.readU64 (b.dataPtr 0 + PvOff.totalPendingShares)).toNat +
          ((serializeTxWithCpi c metas signers ix progId hCpi).readU64
            (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat =
          ((serializeTxWithCpi c metas signers ix progId hCpi).readU64 (b.dataPtr 0 + PvOff.totalPendingShares)).toNat +
          (t.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat) :
    Nonempty (VaultQueueEffect progId c (commitTx c metas signers t)) := by
  have own {i : Fin (n + 3)} (owned : accOwner (serializeTxWithCpi c metas signers ix progId hCpi)
      (b.slotPtr i.val) = readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) b.progIdPtr) :
      accOwner b.sPre (b.slotPtr i.val) = progId :=
    ((SlotFrameAuto.readCpi accOwner b (b.slotPtr i.val)).symm.trans owned).trans
      ((SlotFrameAuto.readCpi readPubkey b b.progIdPtr).trans b.lift_progId)
  obtain ⟨va, vold, vo, vs, vmag, vspan⟩ := b.unpack_owned_magic_slot (i := 0) (sz := PvOff.size)
    (nd 0) (by decide) (own (by simpa only [Fin.val_zero] using vowned))
    (by simpa only [Fin.val_zero, serializeTxWithCpi_readU64, TxSlotBundle.sPre] using vlen)
    (by simpa only [Fin.val_zero, serializeTxWithCpi_readU32, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
          PvOff.magic, u64_add_0] using vmagic)
  obtain ⟨ra, rold, ro, rs, rmag, rspan⟩ := b.unpack_owned_magic_slot (i := 1) (sz := PvRecOff.size)
    (nd 1) (by decide) (own (by simpa only [Fin.val_one] using rowned))
    (by simpa only [Fin.val_one, serializeTxWithCpi_readU64, TxSlotBundle.sPre] using rlen)
    (by simpa only [Fin.val_one, serializeTxWithCpi_readU32, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
          PvRecOff.magic, u64_add_0] using rmagic)
  have disjoint : spansDisjoint (b.dataPtr 0) PvOff.size (b.dataPtr 1) PvRecOff.size :=
    b.lift_disj_data (fun h => Nat.zero_ne_one (congrArg Fin.val h)) (nd 0) (nd 1)
      (by simp only [TxSlotBundle.acct, AgaveAuto.acctOrEmpty_eq_of_lookup vold, vs, Nat.le_refl])
      (by simp only [TxSlotBundle.acct, AgaveAuto.acctOrEmpty_eq_of_lookup rold, rs, Nat.le_refl])
  have header : STACK_MEM_HI.toNat ≤ (b.slotPtr 0 + ABI.accIsWritableOffset).toNat := by
    have info := b.slot_info (nd 0)
    simp only [Fin.val_zero] at info
    have h2 : ABI.accIsWritableOffset.toNat = 2 := rfl
    have lim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have lower : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have add := u64_add_toNat_noWrap (a := b.slotPtr 0) (b := ABI.accIsWritableOffset) (by omega)
    omega
  obtain ⟨vwritable, frame, pending, aggregate⟩ := body vspan rspan disjoint header
  let s0 := serializeTxWithCpi c metas signers ix progId hCpi
  have dataFrame : MemStackOr s0 t (b.inDirtyDataSlots [0, 1]) := frame.weaken fun _ hx => hx.elim
    (fun h => TypedSimpleWire.in_slot_dirty (nd 0) (by simp) vold vs (vspan.inSpan_sub (by decide) h))
    (fun h => TypedSimpleWire.in_slot_dirty (nd 1) (by simp) rold rs (rspan.inSpan_sub (by decide) h))
  have wr (i : Fin (n + 3)) (g : s0.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) :
      metaIsWritable metas (b.key i) = true := (b.slot_info (nd i)).2.2.2.2.2.2.2.2.1.mp g
  obtain ⟨vb, vpost, voe, vse, _, _, _, v32, v64, _⟩ :=
    b.commitTx_dirty_readback_of_dataWrites rfl dataFrame (nd 0) vold (wr 0 vwritable)
  obtain ⟨rb, rpost, roe, rse, _, _, _, r32, r64, rkey⟩ :=
    b.commitTx_dirty_readback_of_dataWrites rfl dataFrame (nd 1) rold (wr 1 rwritable)
  let W := fun x => inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8 x ∨
    inSpan (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) 64 x
  have clean0 (off w : Ptr) (fit : off.toNat + w.toNat ≤ PvOff.totalPendingShares.toNat) :
      Avoids (b.dataPtr 0 + off) w W := fun _ hx h => h.elim
    (not_inSpan_of_spansDisjoint
      (FrameAuto.fields_disjoint vspan (Nat.le_trans fit (by decide)) (by decide) (Or.inl fit)).symm hx)
    (vspan.disj_other rspan (Nat.le_trans fit (by decide)) (by decide) disjoint hx)
  have clean1 (off w : Ptr) (fit : off.toNat + w.toNat ≤ PvRecOff.pendingWithdrawShares.toNat) :
      Avoids (b.dataPtr 1 + off) w W := fun _ hx h => h.elim
    (rspan.disj_other vspan (Nat.le_trans fit (by decide)) (by decide) disjoint.symm hx)
    (not_inSpan_of_spansDisjoint
      (FrameAuto.fields_disjoint rspan (Nat.le_trans fit (by decide)) (by decide) (Or.inl fit)).symm hx)
  have preU64 {i : Fin (n + 3)} {a : ChainAcct} (old : c.accts (b.key i) = some a)
      (off : UInt64) (fit : off.toNat + 8 ≤ a.data.size) :
      s0.readU64 (b.dataPtr i.val + off) = byteArrayReadU64 a.data off.toNat :=
    (serializeTxWithCpi_readU64 ..).trans (ChainLiveness.serializeTx_slot_readU64_at
      c metas signers ix progId b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (nd i)) old off fit)
  have postU64 {i : Fin (n + 3)} {a a' : ChainAcct} {off : UInt64}
      (h64 : ∀ k, k + 8 ≤ a.data.size → byteArrayReadU64 a'.data k = t.readU64 (b.dataPtr i.val + UInt64.ofNat k))
      (fit : off.toNat + 8 ≤ a.data.size) :
      byteArrayReadU64 a'.data off.toNat = t.readU64 (b.dataPtr i.val + off) := by
    simpa only [UInt64.ofNat_toNat] using h64 off.toNat fit
  have cleanU64 {i : Fin (n + 3)} {a a' : ChainAcct} {sz : UInt64} (old : c.accts (b.key i) = some a)
      (hsz : a.data.size = sz.toNat) (sv : SpanValid (b.dataPtr i.val) sz)
      (h64 : ∀ k, k + 8 ≤ a.data.size → byteArrayReadU64 a'.data k = t.readU64 (b.dataPtr i.val + UInt64.ofNat k))
      (off : UInt64) (fit : off.toNat + 8 ≤ sz.toNat) (cl : Avoids (b.dataPtr i.val + off) 8 W) :
      byteArrayReadU64 a'.data off.toNat = byteArrayReadU64 a.data off.toNat :=
    (postU64 h64 (hsz ▸ fit)).trans ((frame.readU64_outside sv fit cl).trans (preU64 old off (hsz ▸ fit)))
  have preKey : readPubkey s0 (b.dataPtr 1 + PvRecOff.vault) = byteArrayReadPubkey ra.data PvRecOff.vault.toNat :=
    (serializeTxWithCpi_readPubkey ..).trans (ChainLiveness.serializeTx_slot_readPubkey_at
      c metas signers ix progId b.hB (Nat.lt_of_lt_of_le (by omega : 1 < n + 3) b.hLen) (b.hNonDup 1 (nd 1))
      rold _ (rs ▸ (by decide : PvRecOff.vault.toNat + 32 ≤ PvRecOff.size.toNat)))
  have magicEq {i : Fin (n + 3)} {a a' : ChainAcct} {sz : UInt64} {m : UInt32}
      (sv : SpanValid (b.dataPtr i.val) sz) (hsz : a.data.size = sz.toNat) (fit : 0 + 4 ≤ sz.toNat)
      (h32 : ∀ k, k + 4 ≤ a.data.size → byteArrayReadU32 a'.data k = t.readU32 (b.dataPtr i.val + UInt64.ofNat k))
      (cl : Avoids (b.dataPtr i.val + 0) 4 W)
      (hpre : s0.readU32 (b.dataPtr i.val + 0) = m) (hmag : byteArrayReadU32 a.data 0 = m) :
      byteArrayReadU32 a'.data 0 = byteArrayReadU32 a.data 0 := by
    rw [h32 0 (hsz ▸ fit)]
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, serializeTxWithCpi_readU32] using
      (frame.readU32_outside (off := 0) sv fit cl).trans (hpre.trans hmag.symm)
  refine ⟨{
    vault := b.key 0, receipt := b.key 1, beforeVault := va, afterVault := vb, beforeRec := ra, afterRec := rb,
    oldVault := vold, newVault := vpost, oldRec := rold, newRec := rpost,
    vaultOwner := vo, vaultSize := vs, vaultMagic := vmag, vaultOwnerEq := voe, vaultSizeEq := vse,
    vaultMagicEq := magicEq vspan vs (by decide) v32 (clean0 0 4 (by decide)) vmagic vmag,
    totalEq := cleanU64 vold vs vspan v64 PvOff.totalShares (by decide) (clean0 _ 8 (by decide)),
    recOwner := ro, recSize := rs, recMagic := rmag,
    recBinding := preKey.symm.trans (binding.trans (SlotFrameAuto.keyAt b 0 (nd 0))),
    recOwnerEq := roe, recSizeEq := rse,
    recMagicEq := magicEq rspan rs (by decide) r32 (clean1 0 4 (by decide)) rmagic rmag,
    recBindingEq := by
      rw [rkey _ (rs ▸ (by decide : PvRecOff.vault.toNat + 32 ≤ PvRecOff.size.toNat))]
      simpa only [Fin.val_one, UInt64.ofNat_toNat] using
        (frame.readPubkey_outside rspan (by decide) (clean1 _ 32 (by decide))).trans preKey,
    sharesEq := cleanU64 rold rs rspan r64 PvRecOff.shares (by decide) (clean1 _ 8 (by decide)),
    pendingBound := by
      rw [postU64 r64 (rs ▸ (by decide : PvRecOff.pendingWithdrawShares.toNat + 8 ≤ _)),
        ← preU64 rold PvRecOff.shares (rs ▸ (by decide : PvRecOff.shares.toNat + 8 ≤ _))]
      exact pending,
    aggregate := by
      rw [postU64 v64 (vs ▸ (by decide : PvOff.totalPendingShares.toNat + 8 ≤ _)),
        postU64 r64 (rs ▸ (by decide : PvRecOff.pendingWithdrawShares.toNat + 8 ≤ _)),
        ← preU64 rold PvRecOff.pendingWithdrawShares (rs ▸ (by decide : _ + 8 ≤ _)),
        ← preU64 vold PvOff.totalPendingShares (vs ▸ (by decide : _ + 8 ≤ _))]
      exact aggregate,
    frame := AgaveAuto.accountFrame_of_avoid b.hB rfl dataFrame (AgaveAuto.SlotsAvoid.of_dirtyDataSlots
      fun i hi => (by simpa using hi : i.val = 0 ∨ i.val = 1).elim
        (fun eq => Or.inl (congrArg b.key (Fin.ext eq)))
        (fun eq => Or.inr (congrArg b.key (Fin.ext eq)))) }⟩
end Percolator.Verify.AbstractShareLedgerVault
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVault."
