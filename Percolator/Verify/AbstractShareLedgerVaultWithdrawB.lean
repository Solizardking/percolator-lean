import Percolator.Verify.AbstractShareLedgerVaultWithdrawA
namespace Percolator.Verify.AbstractShareLedgerVaultWithdraw
open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerVault
open Percolator.Verify.AbstractShareLedgerVaultOps LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
/-- Shared queue + fresh NAV + spot alignment decomposition with config and market-count witnesses. -/
theorem withdraw_nav_execution_core {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs} {n slot : UInt64}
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
      u.cpiHandler = s.cpiHandler ∧ u.linkedCalleeProgs = s.linkedCalleeProgs ∧
      u.stackSp.toNat ≤ s.stackSp.toNat ∧ 40 ≤ v.stackSp.toNat := by
  have writeLinked (q : SvmState) (p value : UInt64) :
      (q.writeU64 p value).linkedCalleeProgs = q.linkedCalleeProgs := rfl
  unfold Percolator.Verify.AbstractVaultWithdrawExists.hwNav Percolator.Verify.AbstractVaultWithdrawExists.hwN2 at run
  svm_symexec +split run
  all_goals
    obtain ⟨⟨cap, nav⟩, v, navRun, tail⟩ := (bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, aligned, spotRun, tail⟩ := (bind_ok_iff ..).mp tail
    have navEffect := vault_nav_stack (by
      have := hstack.1
      omega) (by
      have := hstack.2
      omega) navRun
    have navFrame := navEffect.1
    have count : (v.readU64 (mCtx + 16)).toNat ≤ 255 := by
      have stored : v.readU64 (mCtx + 16) = nMkts := by svm_pres_close
      have hn1 := u64_sub_toNat_noWrap (a := n) (b := 1) (by
        change 1 ≤ n.toNat
        omega)
      rw [stored]
      apply Percolator.Verify.AbstractShareLedgerVaultDeposit.deposit_count_bound _ _ hpvDepositMktCount
      · rw [hn1]
        change n.toNat - 1 ≤ 255
        omega
      · rw [hn1]
        change 10 ≤ n.toNat - 1
        omega
    have spotEffect := Percolator.Verify.AbstractShareLedgerVaultDeposit.deposit_spot_stack (by
      have := hstack.1
      have := navEffect.2.1
      omega) (by
      have := hstack.2
      have := navEffect.2.2
      omega) count spotRun
    have loaded : v.readU64 (mCtx + 16) = s₅.readU64 (mCtx + 16) := by svm_pres_close
    have nmBound : (if (s.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm) == 0) = true
        then n - 11 else s₅.readU64 (mCtx + 16)).toNat ≤ 255 := by
      split
      · rw [u64_sub_toNat_noWrap (a := n) (b := 11) enough]
        change n.toNat - 11 ≤ 255
        omega
      · rw [← loaded]
        exact count
    have countFit : 11 + (if (s.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm) == 0) = true
        then n - 11 else s₅.readU64 (mCtx + 16)).toNat ≤ n.toNat := by
      have hn := UInt64.le_iff_toNat_le.mp hreq_3
      simp only [beq_iff_eq] at nmBound ⊢
      rw [u64_add_toNat_noWrap (by
        change 11 + _ < 2 ^ 64
        omega)] at hn
      exact hn
    have prefixStack : MathSpecs.StackStep s v 216 := ⟨by
      have := hstack.1
      have := navEffect.2.1
      omega, by
      have := hstack.2
      have := navEffect.2.2
      omega⟩
    refine ⟨_, _, cap, nav, _, _, v, aligned, by svm_frame_close, ?_, navRun, navEffect.1, prefixStack,
      spotEffect.1, MathSpecs.StackStep.trans (k1 := 216) (k2 := 2080) prefixStack spotEffect.2,
      spotRun, tail, countFit, ?_,
      ⟨s₁, by svm_frame_close, withdraw_count_pfl_length_core hpvDepositMktCount⟩,
      by simp only [hs₅, hs₄, hs₃, hs₂, hs₁, SymExec.withStackSp, writeU64_cpiHandler],
      by simp only [hs₅, hs₄, hs₃, hs₂, hs₁, SymExec.withStackSp, writeLinked],
      hstack.2, by
      have := hstack.1
      have := navEffect.2.1
      omega⟩
    · have stored : s₅.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) =
          s.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) -
          (if s.readU64 (ix.ptr + 1) ≥
            s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) then
              s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
            else s.readU64 (ix.ptr + 1)) := by svm_pres_close
      rw [stored, u64_sub_toNat_noWrap hsub]
      split
      · rename_i ge
        rw [Nat.min_eq_right (UInt64.le_iff_toNat_le.mp ge)]
      · rename_i less
        rw [Nat.min_eq_left (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp less)))]
    · intro positive
      first
      | exact ⟨s₁, by svm_frame_close, hcursor⟩
      | have hpos := UInt64.lt_iff_toNat_lt.mp positive
        have nle := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hc)
        change 11 ≤ n.toNat at enough
        change n.toNat ≤ 11 at nle
        change 0 < _ at hpos
        omega
/-- The successful ledger update keeps the receipt exactly when it retains shares. -/
theorem vault_withdraw_ledger_of_fields {progId vault rec : Pubkey} {c post : Chain}
    {keys : List Pubkey} {dead burn : Nat} (inv : VaultShareLedgerInv progId vault keys dead c)
    (receipt : VaultRecBound progId vault c rec) (covered : burn ≤ vaultSharesOf c rec)
    (live : isLiveVault progId post vault) (total : vaultTotalShares post vault = vaultTotalShares c vault - burn)
    (pendingTotal : vaultTotalPendingShares post vault =
      vaultTotalPendingShares c vault - min burn (vaultPendingOf c rec))
    (shares : vaultSharesOf post rec = vaultSharesOf c rec - burn)
    (pending : vaultPendingOf post rec = vaultPendingOf c rec - burn)
    (others : ∀ k, k ≠ rec → (VaultRecBound progId vault post k ↔ VaultRecBound progId vault c k))
    (cleanShares : ∀ k ∈ keys, k ≠ rec → vaultSharesOf post k = vaultSharesOf c k)
    (cleanPending : ∀ k ∈ keys, k ≠ rec → vaultPendingOf post k = vaultPendingOf c k)
    (retained : vaultSharesOf c rec - burn ≠ 0 → VaultRecBound progId vault post rec)
    (closed : vaultSharesOf c rec - burn = 0 → ¬ VaultRecBound progId vault post rec) :
    let keys' := if vaultSharesOf c rec - burn = 0 then keys.filter (fun k => k != rec) else keys
    VaultShareLedgerInv progId vault keys' dead post := by
  have member := inv.receipts.complete rec receipt
  have bound : burn ≤ vaultSharesSum c keys := Nat.le_trans covered (le_sumMap_of_mem member)
  have phase : DeadPhase DEAD_PV_SHARES.toNat (vaultTotalShares post vault) dead := by
    rw [total]
    exact withdraw_dead_phase inv.phase inv.totalShares_eq bound
  have order : vaultPendingOf post rec ≤ vaultSharesOf post rec := by
    rw [shares, pending]
    exact withdraw_pending_le (inv.pending_le rec member)
  obtain ⟨a, lookup, owner, size, magic⟩ := live
  have owned : (post.acctOrEmpty vault).owner = progId := by
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup]
    exact owner
  dsimp only
  split
  · rename_i empty
    have enumeration := inv.receipts.close (closed empty) others
    have zero : vaultSharesOf post rec = 0 := shares.trans empty
    have pendingZero : vaultPendingOf post rec = 0 := Nat.eq_zero_of_le_zero (zero ▸ order)
    refine ⟨enumeration, ⟨a, lookup⟩, owned, ⟨a, lookup, owner, size, magic⟩, ?_, phase, ?_, ?_⟩
    · rw [total]
      exact withdraw_closed_share_sum inv.receipts.nodup member inv.totalShares_eq covered shares zero cleanShares
    · rw [pendingTotal]
      exact withdraw_closed_pending_sum inv.receipts.nodup member inv.totalPendingShares_eq
        pending pendingZero cleanPending
    · intro k hk
      obtain ⟨hk, different⟩ := List.mem_filter.mp hk
      have ne : k ≠ rec := by simpa using different
      rw [cleanShares k hk ne, cleanPending k hk ne]
      exact inv.pending_le k hk
  · rename_i nonempty
    have enumeration : ReceiptEnumeration vaultReceiptLayout progId vault keys post := by
      apply inv.receipts.topup
      intro k
      by_cases same : k = rec
      · subst k
        exact ⟨fun _ => receipt, fun _ => retained nonempty⟩
      · exact others k same
    refine ⟨enumeration, ⟨a, lookup⟩, owned, ⟨a, lookup, owner, size, magic⟩, ?_, phase, ?_, ?_⟩
    · rw [total]
      exact withdraw_share_sum inv.receipts.nodup member inv.totalShares_eq covered shares cleanShares
    · rw [pendingTotal]
      exact withdraw_pending_sum inv.receipts.nodup member inv.totalPendingShares_eq pending cleanPending
    · intro k hk
      by_cases same : k = rec
      · exact same ▸ order
      · rw [cleanShares k hk same, cleanPending k hk same]
        exact inv.pending_le k hk
/-- Field readback preserves every tracked vault, including a withdrawal from another vault. -/
theorem vault_withdraw_ledger_cases {progId vault target rec : Pubkey} {c post : Chain}
    {keys : List Pubkey} {dead burn : Nat} (inv : VaultShareLedgerInv progId vault keys dead c)
    (oldSize : PvOff.size.toNat ≤ (c.acctOrEmpty target).data.size)
    (postSize : PvOff.size.toNat ≤ (post.acctOrEmpty target).data.size) (receipt : VaultRecBound progId target c rec)
    (covered : burn ≤ vaultSharesOf c rec) (live : target = vault → isLiveVault progId post target)
    (total : vaultTotalShares post target = vaultTotalShares c target - burn)
    (pendingTotal : vaultTotalPendingShares post target =
      vaultTotalPendingShares c target - min burn (vaultPendingOf c rec))
    (shares : vaultSharesOf post rec = vaultSharesOf c rec - burn)
    (pending : vaultPendingOf post rec = vaultPendingOf c rec - burn) (identity : ∀ k, k ≠ target → k ≠ rec →
      (VaultRecBound progId vault post k ↔ VaultRecBound progId vault c k))
    (owned : ∀ k a, k ≠ target → k ≠ rec → c.accts k = some a → a.owner = progId →
      ∃ a', post.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (retained : vaultSharesOf c rec - burn ≠ 0 → VaultRecBound progId target post rec)
    (closed : vaultSharesOf c rec - burn = 0 → byteArrayReadU32 (post.acctOrEmpty rec).data 0 = MAGIC_CLOSED) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead post := by
  have notReceipt {ch : Chain} (sz : PvOff.size.toNat ≤ (ch.acctOrEmpty target).data.size)
      {bound : Pubkey} : ¬ VaultRecBound progId bound ch target := by
    rintro ⟨a, lookup, _, size, _⟩
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup, size] at sz
    exact (by decide : ¬ PvOff.size.toNat ≤ vaultReceiptLayout.size) sz
  have recTarget {ch : Chain} (h : VaultRecBound progId target ch rec)
      {bound : Pubkey} (hb : VaultRecBound progId bound ch rec) : bound = target := by
    obtain ⟨a, lookup, _, _, _, binding⟩ := hb
    obtain ⟨b, before, _, _, _, targetBinding⟩ := h
    obtain rfl := Option.some.inj (lookup.symm.trans before)
    exact binding.symm.trans targetBinding
  have postBinding {bound : Pubkey} (boundRec : VaultRecBound progId bound post rec) : bound = target := by
    by_cases empty : vaultSharesOf c rec - burn = 0
    · exact False.elim (vault_closed_not_receipt (closed empty) boundRec)
    · exact recTarget (retained empty) boundRec
  have dataSame {k : Pubkey} (notTarget : k ≠ target) (notRec : k ≠ rec)
      (account : ∃ a, c.accts k = some a ∧ a.owner = progId) :
      (post.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    obtain ⟨a, lookup, owner⟩ := account
    obtain ⟨a', after, _, data⟩ := owned k a notTarget notRec lookup owner
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup, AgaveAuto.acctOrEmpty_eq_of_lookup after]
    exact data
  have receiptData {k : Pubkey} (member : k ∈ keys) (notRec : k ≠ rec) :
      (post.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    have boundRec := inv.receipts.sound k member
    have notTarget : k ≠ target := fun equal => notReceipt oldSize (equal ▸ boundRec)
    obtain ⟨a, lookup, owner, _⟩ := boundRec
    exact dataSame notTarget notRec ⟨a, lookup, owner⟩
  have cleanShares (k : Pubkey) (member : k ∈ keys) (notRec : k ≠ rec) :
      vaultSharesOf post k = vaultSharesOf c k :=
    congrArg (fun data => (byteArrayReadU64 data PvRecOff.shares.toNat).toNat) (receiptData member notRec)
  have cleanPending (k : Pubkey) (member : k ∈ keys) (notRec : k ≠ rec) :
      vaultPendingOf post k = vaultPendingOf c k :=
    congrArg (fun data => (byteArrayReadU64 data PvRecOff.pendingWithdrawShares.toNat).toNat)
      (receiptData member notRec)
  have receipts (k : Pubkey) (notRec : k ≠ rec) :
      VaultRecBound progId vault post k ↔ VaultRecBound progId vault c k := by
    by_cases equal : k = target
    · exact equal ▸ iff_of_false (notReceipt postSize) (notReceipt oldSize)
    · exact identity k equal notRec
  by_cases tracked : target = vault
  · subst target
    exact ⟨_, vault_withdraw_ledger_of_fields inv receipt covered (live rfl) total pendingTotal
      shares pending receipts cleanShares cleanPending retained (fun e => vault_closed_not_receipt (closed e))⟩
  · have notRec : vault ≠ rec := by
      intro equal
      obtain ⟨a, lookup, _, size, _⟩ := inv.vaultLive
      obtain ⟨b, before, _, recSize, _⟩ := receipt
      obtain rfl := Option.some.inj ((equal ▸ lookup).symm.trans before)
      change a.data.size = 304 at size
      change a.data.size = 152 at recSize
      omega
    obtain ⟨a, lookup, owner, size, magic⟩ := inv.vaultLive
    obtain ⟨a', after, ownerEq, dataEq⟩ := owned vault a (Ne.symm tracked) notRec lookup owner
    have vaultLive : isLiveVault progId post vault := ⟨a', after, ownerEq.trans owner, dataEq ▸ size, dataEq ▸ magic⟩
    have vaultData := dataSame (Ne.symm tracked) notRec ⟨a, lookup, owner⟩
    have allReceipts (k : Pubkey) : VaultRecBound progId vault post k ↔ VaultRecBound progId vault c k := by
      by_cases equal : k = rec
      · exact equal ▸ iff_of_false (fun h => tracked (postBinding h).symm)
          (fun h => tracked (recTarget receipt h).symm)
      · exact receipts k equal
    have listedNotRec (k : Pubkey) (member : k ∈ keys) : k ≠ rec := fun equal =>
      tracked (recTarget receipt (inv.receipts.sound rec (equal ▸ member))).symm
    exact ⟨keys, vault_ledger_of_fields allReceipts vaultLive
      (congrArg (fun data => (byteArrayReadU64 data PvOff.totalShares.toNat).toNat) vaultData)
      (congrArg (fun data => (byteArrayReadU64 data PvOff.totalPendingShares.toNat).toNat) vaultData)
      (fun k member => cleanShares k member (listedNotRec k member))
      (fun k member => cleanPending k member (listedNotRec k member)) inv⟩
end Percolator.Verify.AbstractShareLedgerVaultWithdraw
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultWithdraw."
