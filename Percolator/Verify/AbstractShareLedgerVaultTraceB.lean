import Percolator.Verify.AbstractShareLedgerVaultTraceA
namespace Percolator.Verify.AbstractShareLedgerVaultTrace
open LeanSVM LeanSVM.Verify Percolator LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultTakeover Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open Percolator.Verify.AbstractShareLedgerVaultDeposit Percolator.Verify.AbstractShareLedgerVaultWithdraw
open Percolator.Verify.AbstractShareLedgerVaultWithdrawCommit Percolator.Verify.AbstractShareLedgerVaultWithdrawFinal
open LeanSVM.Verify.TxCommitFrame
theorem withdraw_nav_execution {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs} {n slot : UInt64}
    {ix : LeanSVM.ByteSlice} {s t : SvmState} (valid : SpanValid a.vault.dataPtr PvOff.size)
    (enough : 11 ≤ n.toNat) (bound : n.toNat ≤ 255)
    (room : 2296 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : Percolator.Verify.AbstractVaultWithdrawExists.hwNav a n ix slot s = .ok () t) :
    ∃ (mkt ctx cap nav nm : UInt64) (u v aligned : SvmState),
      MemStackOr s u (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
      (u.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)).toNat =
        (s.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)).toNat - min (s.readU64 (ix.ptr + 1)).toNat
            (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat ∧
      loadFreshPvNav a.vault.dataPtr a.vaultPfl a.percProg ctx slot 0 u = .ok (cap, nav) v ∧
      SymExec.SymFrame (fun _ => False) u v ∧
      MathSpecs.StackStep s v 216 ∧
      SymExec.SymFrame (fun _ => False) v aligned ∧
      MathSpecs.StackStep s aligned 2296 ∧
      pvCheckDepositSpotAligned a.vault.dataPtr a.vaultPfl a.percProg ctx true v = .ok () aligned ∧
      Percolator.Verify.AbstractVaultWithdrawExists.hwB1 a ix slot cap mkt nm aligned = .ok () t ∧
      11 + nm.toNat ≤ n.toNat ∧ (0 < nm → ∃ w, MemStackOr s w (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
        AccountView.nextCursor a.percProg w = .ok mkt w) ∧
      (∃ w, MemStackOr s w (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
        w.readU64 (a.vaultPfl + ABI.accDataLenOffset) = PflOff.size) ∧
      DepositCfg s aligned ∧ u.stackSp.toNat ≤ s.stackSp.toNat := by
  obtain ⟨mkt, ctx, cap, nav, nm, u, v, aligned, h1, h2, navRun, h4, h5, h6, h7, spotRun, tail,
    h10, h11, h12, hU1, hU2, hSp, vRoom⟩ :=
    withdraw_nav_execution_core valid enough bound room hi run
  have cfgNav := deposit_nav_config navRun
  have cfgSpot := deposit_spot_config vRoom spotRun
  exact ⟨mkt, ctx, cap, nav, nm, u, v, aligned, h1, h2, navRun, h4, h5, h6, h7, spotRun, tail,
    h10, h11, h12, ⟨cfgSpot.1.trans (cfgNav.1.trans hU1), cfgSpot.2.trans (cfgNav.2.trans hU2)⟩, hSp⟩
theorem withdraw_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs} {ixMin : UInt64}
    (bounds : AgaveTxBounds c metas signers ix)
    (entry : WithdrawEntry ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) a ixMin) :
    ∃ b : TxSlotBundle c metas signers ix progId 11, (∀ i, b.nonDup i = true) ∧
      [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
        a.mint, a.dexVault, a.tokProg, a.percProg] =
      [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10] := by
  obtain ⟨b0, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := withdraw_entry_bundle bounds entry
  let b : TxSlotBundle c metas signers ix progId 11 := mkCanonBundle bounds b0.hLen
  have fixed : [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
      a.mint, a.dexVault, a.tokProg, a.percProg] =
      [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10] := by
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
    rfl
  refine ⟨b, ?_, fixed⟩
  intro i
  have member : b.slotPtr i.val ∈ [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl,
      a.vaultAuthPda, a.mint, a.dexVault, a.tokProg, a.percProg] := by
    rw [fixed]
    have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
        i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 := by omega
    rcases cases with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
    all_goals simp only [eq, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]
  have valid := b.validInputWithCpi hCpi
  have nd := nonDup_of_marker_on_validInput valid (by
    rw [TxSlotBundle.specs, txAccSpecs_length]
    exact Nat.lt_of_lt_of_le i.isLt b.hLen) (entry.markers _ member)
  simpa only [b, mkCanonBundle, TxSlotBundle.specs, Bool.not_eq_true'] using nd
theorem withdraw_b1_execution_config
    {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs} {ix : LeanSVM.ByteSlice}
    {slot cap mk nm : UInt64} {s t : SvmState} (vspan : SpanValid a.vault.dataPtr PvOff.size)
    (rspan : SpanValid a.receipt.dataPtr PvRecOff.size)
    (disjoint : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size)
    (room : 32 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : Percolator.Verify.AbstractVaultWithdrawExists.hwB1 a ix slot cap mk nm s = .ok () t) :
    ∃ (payout : UInt64) (u : SvmState),
      MemStackOr s u (fun x => inSpan (a.vault.dataPtr + PvOff.totalShares) 8 x ∨
        inSpan (a.receipt.dataPtr + PvRecOff.cumShareSlots) 16 x) ∧ MathSpecs.StackStep s u 16 ∧
      s.readU64 (ix.ptr + 1) ≤ s.readU64 (a.receipt.dataPtr + PvRecOff.shares) ∧
      s.readU64 (ix.ptr + 1) ≤ s.readU64 (a.vault.dataPtr + PvOff.totalShares) ∧
      u.readU64 (a.vault.dataPtr + PvOff.totalShares) =
        s.readU64 (a.vault.dataPtr + PvOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
      Percolator.Verify.AbstractVaultWithdrawExists.hwB2 a (s.readU64 (ix.ptr + 1))
        (s.readU64 (a.receipt.dataPtr + PvRecOff.shares)) payout mk nm u = .ok () t ∧ DepositCfg s u :=
  withdraw_b1_execution_config_core vspan rspan disjoint room hi run
theorem withdraw_clock_execution {s t : SvmState} {slot : UInt64}
    (room : 40 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : PercolatorVault.getClockSlot s = .ok slot t) :
    MemStackOr s t (fun _ => False) ∧ MathSpecs.StackStep s t 40 ∧ DepositCfg s t := by
  unfold PercolatorVault.getClockSlot at run
  svm_symexec run
  have cfg := deposit_clock_config hclock
  refine ⟨by svm_frame_close, hstack, ?_⟩
  simpa only [DepositCfg, hs₁, SymExec.withStackSp] using cfg
theorem withdraw_payment_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {u t : SvmState}
    {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs} {payout mk nm : UInt64} {trails : List AccountView}
    (b : TxSlotBundle c metas signers ix progId 11) (nd : ∀ i, b.nonDup i = true)
    (bindings : [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
      a.mint, a.dexVault, a.tokProg, a.percProg] =
      [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10])
    (handler : u.cpiHandler = hCpi) (unlinked : u.linkedCalleeProgs = [])
    (room : 1265 ≤ u.stackSp.toNat) (hi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (trailing : nm.toNat ≤ 8) (trailLength : trails.length = nm.toNat) (trailPath : TakeoverTrailPath u mk trails)
    (trailSlots : ∀ a ∈ trails, ∃ i, a = (txSlotLayout c metas signers ix progId hCpi b.hB).slotPtr i)
    (entryLengths : ∀ i, (u.readU64 ((txSlotLayout c metas signers ix progId hCpi b.hB).lamportsPtr i + 8)).toNat =
        (txSlotLayout c metas signers ix progId hCpi b.hB).origLen i) (pflSize : (b.acct 5).data.size ≠ 165)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi b.hB) hCpi)
    (ledger : VaultShareLedgerInv progId vault keys dead (commitTx c metas signers u))
    (frame : MemStackOr b.sPre u (withdrawFootprint b)) (positive : payout > 0)
    (run : Percolator.Verify.AbstractVaultWithdrawExists.hwCpi a payout mk nm u = .ok () t) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead (commitTx c metas signers t) :=
  withdraw_payment_preserves_shared b nd bindings handler unlinked room hi trailing
    trailLength trailPath trailSlots entryLengths pflSize env ledger frame positive run
theorem withdraw_untracked_frame {progId vault target rec : Pubkey} {c post : Chain}
    {keys : List Pubkey} {dead : Nat} (inv : VaultShareLedgerInv progId vault keys dead c)
    (frame : AgaveAuto.AccountFrame c post (fun k => k = target ∨ k = rec))
    (different : target ≠ vault) (receipt : VaultRecBound progId target c rec)
    (oldSize : PvOff.size.toNat ≤ (c.acctOrEmpty target).data.size)
    (postSize : PvOff.size.toNat ≤ (post.acctOrEmpty target).data.size)
    (postRec : ¬ VaultRecBound progId vault post rec) :
    VaultShareLedgerInv progId vault keys dead post := by
  have oldPool : ¬ VaultRecBound progId vault c target := by
    rintro ⟨a, lookup, _, size, _⟩
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup, size] at oldSize
    exact (by decide : ¬ PvOff.size.toNat ≤ vaultReceiptLayout.size) oldSize
  have postPool : ¬ VaultRecBound progId vault post target := by
    rintro ⟨a, lookup, _, size, _⟩
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup, size] at postSize
    exact (by decide : ¬ PvOff.size.toNat ≤ vaultReceiptLayout.size) postSize
  have oldRec : ¬ VaultRecBound progId vault c rec := by
    rintro ⟨a, lookup, _, _, _, binding⟩
    obtain ⟨b, before, _, _, _, targetBinding⟩ := receipt
    have equal := Option.some.inj (lookup.symm.trans before)
    subst b
    exact different (targetBinding.symm.trans binding)
  have receiptEq (k : Pubkey) : VaultRecBound progId vault post k ↔ VaultRecBound progId vault c k := by
    by_cases pool : k = target
    · subst k
      exact iff_of_false postPool oldPool
    · by_cases recEq : k = rec
      · subst k
        exact iff_of_false postRec oldRec
      · exact withdraw_clean_receipt_iff_shared frame (not_or.mpr ⟨pool, recEq⟩)
  have dataEq (k : Pubkey) (clean : ¬ (k = target ∨ k = rec)) (a : ChainAcct)
      (lookup : c.accts k = some a) : (post.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    obtain ⟨b, after, _, data, _⟩ := frame.present k a clean lookup
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup, AgaveAuto.acctOrEmpty_eq_of_lookup after, data]
  have vaultClean : ¬ (vault = target ∨ vault = rec) := not_or.mpr ⟨Ne.symm different, inv.vaultLive.ne_receipt receipt⟩
  obtain ⟨a, lookup, owner, size, magic⟩ := inv.vaultLive
  obtain ⟨b, after, bo, bd, _⟩ := frame.present vault a vaultClean lookup
  have live : isLiveVault progId post vault := ⟨b, after, bo.trans owner, bd ▸ size, bd ▸ magic⟩
  have vaultData := dataEq vault vaultClean a lookup
  have listedData (k : Pubkey) (member : k ∈ keys) :
      (post.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    have r := inv.receipts.sound k member
    have clean : ¬ (k = target ∨ k = rec) := by
      rintro (pool | recEq)
      · exact oldPool (pool ▸ r)
      · exact oldRec (recEq ▸ r)
    obtain ⟨a, lookup, _⟩ := r
    exact dataEq k clean a lookup
  apply vault_ledger_of_fields receiptEq live
  · exact congrArg (fun d => (byteArrayReadU64 d PvOff.totalShares.toNat).toNat) vaultData
  · exact congrArg (fun d => (byteArrayReadU64 d PvOff.totalPendingShares.toNat).toNat) vaultData
  · intro k member
    exact congrArg (fun d => (byteArrayReadU64 d PvRecOff.shares.toNat).toNat) (listedData k member)
  · intro k member
    exact congrArg (fun d => (byteArrayReadU64 d PvRecOff.pendingWithdrawShares.toNat).toNat)
      (listedData k member)
  · exact inv
theorem withdraw_entry_receipt {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 11) (nd : ∀ i, b.nonDup i = true)
    (recOwner : (b.acct 1).owner = progId) (recSize : (b.acct 1).data.size = PvRecOff.size.toNat)
    (oldMagic : b.sPre.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC)
    (oldBinding : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.vault) = b.key 0) :
    VaultRecBound progId (b.key 0) c (b.key 1) ∧
      (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat = vaultSharesOf c (b.key 1) ∧
      (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat = vaultPendingOf c (b.key 1) := by
  have pre32 (i : Fin 11) (nd : b.nonDup i = true) (off : UInt64)
      (fit : off.toNat + 4 ≤ (b.acct i).data.size) :
      b.sPre.readU32 (b.dataPtr i.val + off) = byteArrayReadU32 (b.acct i).data off.toNat := by
    simpa only [Fin.val_one, UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
      TxSlotBundle.slotPtr, TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta]
      using serializeTx_slot_readU32 c metas signers ix progId b.hB
        (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) off.toNat fit
  have pre64 (i : Fin 11) (nd : b.nonDup i = true) (off : UInt64)
      (fit : off.toNat + 8 ≤ (b.acct i).data.size) :
      b.sPre.readU64 (b.dataPtr i.val + off) = byteArrayReadU64 (b.acct i).data off.toNat := by
    simpa only [Fin.val_one, UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
      TxSlotBundle.slotPtr, TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta]
      using serializeTx_slot_readU64 c metas signers ix progId b.hB
        (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) off.toNat fit
  have preKey : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.vault) =
      byteArrayReadPubkey (b.acct 1).data PvRecOff.vault.toNat := by
    simpa only [Fin.val_one, UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
      TxSlotBundle.slotPtr, TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta]
      using serializeTx_slot_readPubkey c metas signers ix progId b.hB
        (Nat.lt_of_lt_of_le (by decide : 1 < 11) b.hLen) (b.hNonDup 1 (nd 1))
        PvRecOff.vault.toNat (by
          change PvRecOff.vault.toNat + 32 ≤ (b.acct 1).data.size
          rw [recSize]
          decide)
  have oldLookup : c.accts (b.key 1) = some (b.acct 1) := by
    cases lookup : c.accts (b.key 1) with
    | none =>
      have zero : (b.acct 1).data.size = 0 := by
        change (c.acctOrEmpty (b.key 1)).data.size = 0
        simp [Chain.acctOrEmpty, lookup]
      rw [recSize] at zero
      exact False.elim ((by decide : PvRecOff.size.toNat ≠ 0) zero)
    | some a =>
      have account : b.acct 1 = a := AgaveAuto.acctOrEmpty_eq_of_lookup lookup
      rw [account]
  have oldRec : VaultRecBound progId (b.key 0) c (b.key 1) := by
    refine ⟨b.acct 1, oldLookup, recOwner, recSize, ?_, ?_⟩
    · exact (pre32 1 (nd 1) PvRecOff.magic (by
      rw [recSize]
      decide)).symm.trans oldMagic
    · exact preKey.symm.trans oldBinding
  refine ⟨oldRec, ?_, ?_⟩
  · exact congrArg UInt64.toNat (pre64 1 (nd 1) PvRecOff.shares (by
      rw [recSize]
      decide))
  · exact congrArg UInt64.toNat (pre64 1 (nd 1) PvRecOff.pendingWithdrawShares (by
      rw [recSize]
      decide))
theorem withdraw_original_lengths {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {u : SvmState} (b : TxSlotBundle c metas signers ix progId 11)
    (nd : ∀ i, b.nonDup i = true) (frame : MemStackOr b.sPre u (withdrawFootprint b)) :
    ∀ i, (u.readU64 ((txSlotLayout c metas signers ix progId hCpi b.hB).lamportsPtr i + 8)).toNat =
      (txSlotLayout c metas signers ix progId hCpi b.hB).origLen i := by
  intro i
  let L := txSlotLayout c metas signers ix progId hCpi b.hB
  have addr : L.lamportsPtr i + 8 = L.slotPtr i + ABI.accDataLenOffset := by
    change L.slotPtr i + ABI.accLamportsOffset + 8 = _
    rw [u64_add_assoc]
    rfl
  rw [addr]
  have valid := b.validInputWithCpi hCpi
  have preLength : ((b.sPreCpi hCpi).readU64 (L.slotPtr i + ABI.accDataLenOffset)).toNat = L.origLen i := by
    have h := valid.slotsValid i.val.val i.val.isLt
    have ihi : i.val.val < b.specs.length := i.val.isLt
    have nondup : (b.specs[i.val.val]'ihi).isDup = false := i.property
    unfold ValidAccSlot at h
    split at h
    · rename_i duplicate
      exact False.elim (Bool.false_ne_true (nondup.symm.trans duplicate))
    · exact congrArg UInt64.toNat h.2.2.2.2.2.2.2.1
  by_cases early : i.val.val < 11
  · let j : Fin 11 := ⟨i.val.val, early⟩
    have after := ((withdraw_pre_cpi_facts b nd frame).1 j).2
    have head := (b.slot_info (nd j)).2.2.2.2.2.2.1
    have before : ((b.sPreCpi hCpi).readU64 (b.slotPtr j.val + ABI.accDataLenOffset)).toNat =
        (b.acct j).data.size := by
      rw [b.sPreCpi_readU64, head]
      exact deposit_size_nat b j (nd j)
    exact after.trans (before.symm.trans preLength)
  · have jhi : i.val.val < b.specs.length := i.val.isLt
    have order : (b.slotPtr 3).toNat ≤ (L.slotPtr i).toNat := by
      change (accPtr ACC_MEM_LO b.specs 3).toNat ≤ (accPtr ACC_MEM_LO b.specs i.val.val).toNat
      rw [valid.accPtr_toNat (by omega), valid.accPtr_toNat (by omega)]
      have := accOffsetNat_mono (accs := b.specs) (by omega : 3 ≤ i.val.val) (Nat.le_of_lt jhi)
      omega
    have fits := L.fits i
    have off : (L.slotPtr i + ABI.accDataLenOffset).toNat = (L.slotPtr i).toNat + 80 :=
      u64_add_toNat_noWrap (by
        change (L.slotPtr i).toNat + 80 < 2 ^ 64
        omega)
    have same : u.readU64 (L.slotPtr i + ABI.accDataLenOffset) =
        (b.sPreCpi hCpi).readU64 (L.slotPtr i + ABI.accDataLenOffset) := by
      apply readU64_eq_of_memEqRange (by
        rw [off]
        omega)
      intro x hit
      apply withdraw_suffix_frame b nd frame x
      unfold inSpan at hit
      rw [off] at hit
      omega
    rw [same]
    exact preLength
end Percolator.Verify.AbstractShareLedgerVaultTrace
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultTrace."
