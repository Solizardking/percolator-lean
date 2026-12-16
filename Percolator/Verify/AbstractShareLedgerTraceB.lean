import Percolator.Verify.AbstractShareLedgerTraceA
namespace Percolator.Verify.AbstractShareLedgerTrace
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.PercolatorVault
/-- Failed transactions discard every intermediate write. -/
theorem compiled_revert {dispatch : Ptr → SolanaM Unit} {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {error : UInt64} {post : SvmState}
    (run : dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post) :
    executeChainTxnWithCpi c progId dispatch metas signers ix hCpi = c := by
  unfold executeChainTxnWithCpi
  dsimp only
  rw [run]
theorem ins_compiled_revert_preserves {progId pool : Pubkey} {keys : List Pubkey} {dead : Nat}
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {error : UInt64} {post : SvmState} (run : InsuranceModule.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post)
    (h : InsShareLedgerInv progId pool keys dead c) : InsShareLedgerInv progId pool keys dead
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) := by
  rw [compiled_revert run]
  exact h
theorem vault_compiled_revert_preserves {progId vault : Pubkey} {keys : List Pubkey} {dead : Nat}
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {error : UInt64} {post : SvmState} (run : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post)
    (h : VaultShareLedgerInv progId vault keys dead c) : VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  rw [compiled_revert run]
  exact h
private theorem acctOrEmpty_of_some {c : Chain} {k : Pubkey} {a : ChainAcct}
    (h : c.accts k = some a) : c.acctOrEmpty k = a := by
  unfold Chain.acctOrEmpty
  rw [h]
/-- A non-owner external instruction preserves the owner's data, permitting lamport credits. -/
theorem external_owned_data {progId ext k : Pubkey} {c c' : Chain}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    (hne : ext ≠ progId) (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c c')
    (own : (c.acctOrEmpty k).owner = progId) (existsAcct : ∃ a, c.accts k = some a) :
    (c'.acctOrEmpty k).owner = progId ∧ (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
  obtain ⟨a, ha⟩ := existsAcct
  rw [acctOrEmpty_of_some ha] at own
  obtain ⟨lam, _, hpost⟩ := run.ownerRule k a ha (by simpa only [own] using hne.symm)
  rw [acctOrEmpty_of_some hpost, acctOrEmpty_of_some ha]
  exact ⟨own, rfl⟩
private theorem magic_zero_of_allZero {a : ChainAcct}
    (zero : ∀ i, i < a.data.size → byteArrayRead a.data i = 0) : byteArrayReadU32 a.data 0 = 0 := by
  have hb : ∀ j : Nat, byteArrayRead a.data j = 0 := fun j =>
    if hj : j < a.data.size then zero j hj else by
      unfold byteArrayRead
      simp [hj]
  unfold byteArrayReadU32
  rw [hb 0, hb 1, hb 2, hb 3]
  decide
/-- External instructions cannot introduce a forged live receipt by assigning its owner. -/
theorem external_liveReceipt_iff {layout : ReceiptLayout} {progId pool ext k : Pubkey} {c c' : Chain}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    (hne : ext ≠ progId) (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c c') :
    isLiveReceiptFor layout progId pool c' k ↔ isLiveReceiptFor layout progId pool c k := by
  constructor
  · rintro ⟨a2, h2, ho2, hs2, hm2, hb2⟩
    have hmag : byteArrayReadU32 a2.data 0 ≠ 0 := fun hz => layout.magic_ne_zero (hm2.symm.trans hz)
    cases h1 : c.accts k with
    | none =>
      exact (hmag (magic_zero_of_allZero (run.assignZeroInit progId k a2 hne.symm (Or.inl h1) h2 ho2))).elim
    | some a1 =>
      by_cases ho1 : a1.owner = progId
      · obtain ⟨lam, _, hpost⟩ := run.ownerRule k a1 h1 (by simpa only [ho1] using hne.symm)
        have heq := Option.some.inj (h2.symm.trans hpost)
        subst a2
        exact ⟨a1, h1, ho1, hs2, hm2, hb2⟩
      · exact (hmag (magic_zero_of_allZero
          (run.assignZeroInit progId k a2 hne.symm (Or.inr ⟨a1, h1, ho1⟩) h2 ho2))).elim
  · rintro ⟨a, ha, ho, hs, hm, hb⟩
    obtain ⟨lam, _, hpost⟩ := run.ownerRule k a ha (by simpa only [ho] using hne.symm)
    exact ⟨{ a with lamports := lam }, hpost, ho, hs, hm, hb⟩
/-- Completeness is preserved without restricting attention to the transaction account list. -/
theorem ReceiptEnumeration.external {layout : ReceiptLayout} {progId pool ext : Pubkey} {c c' : Chain}
    {keys : List Pubkey} {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    (h : ReceiptEnumeration layout progId pool keys c) (hne : ext ≠ progId)
    (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c c') :
    ReceiptEnumeration layout progId pool keys c' :=
  ⟨h.nodup, fun k hk => (external_liveReceipt_iff hne run).mpr (h.sound k hk),
    fun k hk => h.complete k ((external_liveReceipt_iff hne run).mp hk)⟩
theorem ins_external_preserves {progId pool ext : Pubkey} {c c' : Chain}
    {keys : List Pubkey} {dead : Nat} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} (hne : ext ≠ progId)
    (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c c')
    (h : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool keys dead c' := by
  have hp := external_owned_data hne run h.poolOwned h.poolPresent
  obtain ⟨pa, hpa⟩ := h.poolPresent
  have hown : pa.owner = progId := (acctOrEmpty_of_some hpa) ▸ h.poolOwned
  obtain ⟨lam, _, hpost⟩ := run.ownerRule pool pa hpa (by simpa only [hown] using hne.symm)
  have hr : ∀ k ∈ keys, (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    intro k hk
    obtain ⟨a, ha, ho, _, _, _⟩ := h.receipts.sound k hk
    exact (external_owned_data hne run (by simpa only [acctOrEmpty_of_some ha] using ho) ⟨a, ha⟩).2
  have ht : insTotalShares c' pool = insTotalShares c pool :=
    congrArg (fun data => (byteArrayReadU64 data InsPoolOff.totalShares.toNat).toNat) hp.2
  have hd : insDelayOf c' pool = insDelayOf c pool :=
    congrArg (fun data => (byteArrayReadU64 data InsPoolOff.withdrawDelaySlots.toNat).toNat) hp.2
  have hs : ∀ k ∈ keys, insSharesOf c' k = insSharesOf c k :=
    fun k hk => congrArg (fun data => (byteArrayReadU64 data InsRecOff.shares.toNat).toNat) (hr k hk)
  have hq : ∀ k ∈ keys, insPendingOf c' k = insPendingOf c k :=
    fun k hk => congrArg (fun data => (byteArrayReadU64 data InsRecOff.pendingWithdrawShares.toNat).toNat)
      (hr k hk)
  have hsum : insSharesSum c' keys = insSharesSum c keys := sumMap_congr hs
  refine ⟨h.receipts.external hne run, ⟨_, hpost⟩, hp.1, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha, ho, hs, hm⟩ := h.poolLive
    obtain ⟨lam, _, hnew⟩ := run.ownerRule pool a ha (by simpa only [ho] using hne.symm)
    exact ⟨{ a with lamports := lam }, hnew, ho, hs, hm⟩
  · rw [ht, hsum]
    exact h.totalShares_eq
  · rw [ht]
    exact h.phase
  · intro k hk
    rw [hq k hk, hs k hk]
    exact h.pending_le k hk
  · intro k hk hn
    rw [hd]
    exact h.pending_delay k hk ((hq k hk) ▸ hn)
theorem vault_external_preserves {progId vault ext : Pubkey} {c c' : Chain}
    {keys : List Pubkey} {dead : Nat} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners : Pubkey → Prop} (hne : ext ≠ progId)
    (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c c')
    (h : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead c' := by
  have hp := external_owned_data hne run h.vaultOwned h.vaultPresent
  obtain ⟨pa, hpa⟩ := h.vaultPresent
  have hown : pa.owner = progId := (acctOrEmpty_of_some hpa) ▸ h.vaultOwned
  obtain ⟨lam, _, hpost⟩ := run.ownerRule vault pa hpa (by simpa only [hown] using hne.symm)
  have hr : ∀ k ∈ keys, (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    intro k hk
    obtain ⟨a, ha, ho, _, _, _⟩ := h.receipts.sound k hk
    exact (external_owned_data hne run (by simpa only [acctOrEmpty_of_some ha] using ho) ⟨a, ha⟩).2
  have ht : vaultTotalShares c' vault = vaultTotalShares c vault :=
    congrArg (fun data => (byteArrayReadU64 data PvOff.totalShares.toNat).toNat) hp.2
  have htp : vaultTotalPendingShares c' vault = vaultTotalPendingShares c vault :=
    congrArg (fun data => (byteArrayReadU64 data PvOff.totalPendingShares.toNat).toNat) hp.2
  have hs : ∀ k ∈ keys, vaultSharesOf c' k = vaultSharesOf c k :=
    fun k hk => congrArg (fun data => (byteArrayReadU64 data PvRecOff.shares.toNat).toNat) (hr k hk)
  have hq : ∀ k ∈ keys, vaultPendingOf c' k = vaultPendingOf c k :=
    fun k hk => congrArg (fun data => (byteArrayReadU64 data PvRecOff.pendingWithdrawShares.toNat).toNat)
      (hr k hk)
  have hsum : vaultSharesSum c' keys = vaultSharesSum c keys := sumMap_congr hs
  have hpsum : vaultPendingSum c' keys = vaultPendingSum c keys := sumMap_congr hq
  refine ⟨h.receipts.external hne run, ⟨_, hpost⟩, hp.1, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha, ho, hs, hm⟩ := h.vaultLive
    obtain ⟨lam, _, hnew⟩ := run.ownerRule vault a ha (by simpa only [ho] using hne.symm)
    exact ⟨{ a with lamports := lam }, hnew, ho, hs, hm⟩
  · rw [ht, hsum]
    exact h.totalShares_eq
  · rw [ht]
    exact h.phase
  · rw [htp, hpsum]
    exact h.totalPendingShares_eq
  · intro k hk
    rw [hq k hk, hs k hk]
    exact h.pending_le k hk
/-- Fresh creation extends the complete enumeration, regardless of the current supply. -/
theorem ReceiptEnumeration.fresh {layout : ReceiptLayout} {progId pool k : Pubkey}
    {c c' : Chain} {keys : List Pubkey} (h : ReceiptEnumeration layout progId pool keys c)
    (fresh : k ∉ keys) (created : isLiveReceiptFor layout progId pool c' k) (others : ∀ x, x ≠ k →
      (isLiveReceiptFor layout progId pool c' x ↔ isLiveReceiptFor layout progId pool c x)) :
    ReceiptEnumeration layout progId pool (k :: keys) c' := by
  refine ⟨List.nodup_cons.mpr ⟨fresh, h.nodup⟩, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with hx | hx
    · subst x
      exact created
    · exact (others x (fun heq => fresh (heq ▸ hx))).mpr (h.sound x hx)
  · intro x hx
    by_cases heq : x = k
    · exact List.mem_cons.mpr (Or.inl heq)
    · exact List.mem_cons.mpr (Or.inr (h.complete x ((others x heq).mp hx)))
/-- Top-ups preserve the same complete enumeration when receipt identity is unchanged. -/
theorem ReceiptEnumeration.topup {layout : ReceiptLayout} {progId pool : Pubkey}
    {c c' : Chain} {keys : List Pubkey} (h : ReceiptEnumeration layout progId pool keys c)
    (identity : ∀ x, isLiveReceiptFor layout progId pool c' x ↔ isLiveReceiptFor layout progId pool c x) :
    ReceiptEnumeration layout progId pool keys c' :=
  ⟨h.nodup, fun x hx => (identity x).mpr (h.sound x hx),
    fun x hx => h.complete x ((identity x).mp hx)⟩
theorem ins_frame_preserves {progId pool : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (accounts : c'.accts = c.accts) (h : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool keys dead c' := by
  have he : ∀ k, c'.acctOrEmpty k = c.acctOrEmpty k := by
    intro k
    unfold Chain.acctOrEmpty
    rw [accounts]
  have hr : ∀ k, InsRecBound progId pool c' k ↔ InsRecBound progId pool c k := by
    intro k
    unfold InsRecBound isLiveReceiptFor
    rw [accounts]
  have hs : insSharesOf c' = insSharesOf c := by
    funext k
    unfold insSharesOf
    rw [he]
  refine ⟨h.receipts.topup hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [accounts] using h.poolPresent
  · rw [he]
    exact h.poolOwned
  · simpa only [isLiveInsPool, accounts] using h.poolLive
  · simpa only [insTotalShares, insSharesSum, hs, he] using h.totalShares_eq
  · simpa only [insTotalShares, he] using h.phase
  · simpa only [insPendingOf, insSharesOf, he] using h.pending_le
  · simpa only [insPendingOf, insDelayOf, he] using h.pending_delay
theorem vault_frame_preserves {progId vault : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (accounts : c'.accts = c.accts) (h : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead c' := by
  have he : ∀ k, c'.acctOrEmpty k = c.acctOrEmpty k := by
    intro k
    unfold Chain.acctOrEmpty
    rw [accounts]
  have hr : ∀ k, VaultRecBound progId vault c' k ↔ VaultRecBound progId vault c k := by
    intro k
    unfold VaultRecBound isLiveReceiptFor
    rw [accounts]
  have hs : vaultSharesOf c' = vaultSharesOf c := by
    funext k
    unfold vaultSharesOf
    rw [he]
  have hq : vaultPendingOf c' = vaultPendingOf c := by
    funext k
    unfold vaultPendingOf
    rw [he]
  refine ⟨h.receipts.topup hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [accounts] using h.vaultPresent
  · rw [he]
    exact h.vaultOwned
  · simpa only [isLiveVault, accounts] using h.vaultLive
  · simpa only [vaultTotalShares, vaultSharesSum, hs, he] using h.totalShares_eq
  · simpa only [vaultTotalShares, he] using h.phase
  · simpa only [vaultTotalPendingShares, vaultPendingSum, hq, he] using h.totalPendingShares_eq
  · simpa only [vaultPendingOf, vaultSharesOf, he] using h.pending_le
/-- Closure removes exactly the closed receipt, including the auto-close withdrawal case. -/
theorem ReceiptEnumeration.close {layout : ReceiptLayout} {progId pool k : Pubkey}
    {c c' : Chain} {keys : List Pubkey} (h : ReceiptEnumeration layout progId pool keys c)
    (closed : ¬ isLiveReceiptFor layout progId pool c' k) (others : ∀ x, x ≠ k →
      (isLiveReceiptFor layout progId pool c' x ↔ isLiveReceiptFor layout progId pool c x)) :
    ReceiptEnumeration layout progId pool (keys.filter (fun x => x != k)) c' := by
  refine ⟨h.nodup.filter _, ?_, ?_⟩
  · intro x hx
    obtain ⟨hm, hn⟩ := List.mem_filter.mp hx
    exact (others x (by simpa using hn)).mpr (h.sound x hm)
  · intro x hx
    have hn : x ≠ k := fun heq => closed (heq ▸ hx)
    exact List.mem_filter.mpr ⟨h.complete x ((others x hn).mp hx), by simpa using hn⟩
/-- A burn subtracts the same number from supply and the unique receipt, retaining exact slack. -/
theorem withdraw_share_sum {keys : List Pubkey} {f g : Pubkey → Nat} {k : Pubkey}
    {total burn dead : Nat} (nodup : keys.Nodup) (member : k ∈ keys)
    (supply : total = (keys.map f).sum + dead) (covered : burn ≤ f k)
    (changed : g k = f k - burn) (frame : ∀ x ∈ keys, x ≠ k → g x = f x) :
    total - burn = (keys.map g).sum + dead := by
  have hs := sumMap_replace nodup member frame
  have hk := le_sumMap_of_mem (f := f) member
  omega
def liveReceiptB (layout : ReceiptLayout) (progId pool : Pubkey) (c : Chain) (k : Pubkey) : Bool :=
  match c.accts k with
  | none => false
  | some a => a.owner == progId && a.data.size == layout.size &&
      byteArrayReadU32 a.data 0 == layout.magic && byteArrayReadPubkey a.data layout.binding == pool
theorem liveReceiptB_iff {layout : ReceiptLayout} {progId pool k : Pubkey} {c : Chain} :
    liveReceiptB layout progId pool c k = true ↔ isLiveReceiptFor layout progId pool c k := by
  unfold liveReceiptB isLiveReceiptFor
  cases c.accts k with
  | none => simp
  | some a => simp only [Bool.and_eq_true, beq_iff_eq, Option.some.injEq, exists_eq_left']
              exact ⟨fun ⟨⟨⟨ho, hs⟩, hm⟩, hb⟩ => ⟨ho, hs, hm, hb⟩,
                fun ⟨ho, hs, hm, hb⟩ => ⟨⟨⟨ho, hs⟩, hm⟩, hb⟩⟩
def uniqueKeys : List Pubkey → List Pubkey
  | [] => []
  | k :: ks => if k ∈ ks then uniqueKeys ks else k :: uniqueKeys ks
theorem mem_uniqueKeys {x : Pubkey} {keys : List Pubkey} : x ∈ uniqueKeys keys ↔ x ∈ keys := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    unfold uniqueKeys
    split
    · rename_i hk
      rw [ih]
      exact ⟨List.mem_cons_of_mem k, fun hx => by
        rcases List.mem_cons.mp hx with hx | hx
        · exact hx ▸ hk
        · exact hx⟩
    · simp only [List.mem_cons, ih]
end Percolator.Verify.AbstractShareLedgerTrace
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerTrace."
