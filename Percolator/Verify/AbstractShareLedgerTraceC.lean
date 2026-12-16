import Percolator.Verify.AbstractShareLedgerTraceB
namespace Percolator.Verify.AbstractShareLedgerTrace
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.PercolatorVault
private theorem nodup_uniqueKeys (keys : List Pubkey) : (uniqueKeys keys).Nodup := by
  induction keys with
  | nil => exact List.nodup_nil
  | cons k ks ih =>
    unfold uniqueKeys
    split
    · exact ih
    · rename_i hk
      exact List.nodup_cons.mpr ⟨fun hx => hk (mem_uniqueKeys.mp hx), ih⟩
/-- A computed receipt enumeration after an execution. No invariant occurs in this definition. -/
def compiledReceiptKeys (layout : ReceiptLayout) (progId pool : Pubkey) (keys : List Pubkey)
    (metas : List TxAccMeta) (post : Chain) : List Pubkey :=
  (uniqueKeys (keys ++ metas.map TxAccMeta.key)).filter (liveReceiptB layout progId pool post)
/-- Serialized commit cannot modify any account outside the transaction's writable keys. -/
theorem compiled_readOnly_eq {dispatch : Ptr → SolanaM Unit} {progId k : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (readonly : metaIsWritable metas k = false) :
    (executeChainTxnWithCpi c progId dispatch metas signers ix hCpi).accts k = c.accts k := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err _ _ => rfl
  | ok u post =>
    cases u
    exact commitTx_readOnly_eq c metas signers post readonly
/-- Complete enumeration is preserved by every compiled transaction, including fresh creation,
    top-ups, close, auto-close, admin operations, and rollback. Only finite commit support is needed. -/
theorem ReceiptEnumeration.compiled {layout : ReceiptLayout} {progId pool : Pubkey} {c : Chain}
    {keys : List Pubkey} (h : ReceiptEnumeration layout progId pool keys c)
    (dispatch : Ptr → SolanaM Unit) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) :
    let post := executeChainTxnWithCpi c progId dispatch metas signers ix hCpi
    ReceiptEnumeration layout progId pool (compiledReceiptKeys layout progId pool keys metas post) post := by
  dsimp only
  refine ⟨(nodup_uniqueKeys _).filter _, ?_, ?_⟩
  · intro k hk
    exact liveReceiptB_iff.mp (List.mem_filter.mp hk).2
  · intro k hk
    apply List.mem_filter.mpr
    refine ⟨mem_uniqueKeys.mpr ?_, liveReceiptB_iff.mpr hk⟩
    by_cases hm : k ∈ metas.map TxAccMeta.key
    · exact List.mem_append_right _ hm
    · have ro : metaIsWritable metas k = false := by
        unfold metaIsWritable
        apply List.any_eq_false.mpr
        intro m hmem
        have hn : m.key ≠ k := fun heq => hm (List.mem_map.mpr ⟨m, hmem, heq⟩)
        simp only [beq_eq_false_iff_ne.mpr hn, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
      have eq := compiled_readOnly_eq (dispatch := dispatch) (progId := progId)
        (c := c) (signers := signers) (ix := ix) (hCpi := hCpi) ro
      have hpre : isLiveReceiptFor layout progId pool c k := by
        unfold isLiveReceiptFor at hk ⊢
        rw [eq] at hk
        exact hk
      exact List.mem_append_left _ (h.complete k hpre)
theorem InsCompiledStep.receipts {progId pool : Pubkey} {c c' : Chain} {keys : List Pubkey}
    (step : InsCompiledStep progId c c') (h : ReceiptEnumeration insReceiptLayout progId pool keys c) :
    ∃ keys', ReceiptEnumeration insReceiptLayout progId pool keys' c' := by
  cases step with
  | execute metas signers ix hCpi _ _ =>
    exact ⟨_, h.compiled InsuranceModule.dispatch metas signers ix hCpi⟩
  | external ext hne isOffCurve isProgPda allowedSigners run =>
    exact ⟨keys, h.external hne run⟩
  | frame accounts =>
    refine ⟨keys, h.topup ?_⟩
    intro k
    unfold isLiveReceiptFor
    rw [accounts]
theorem VaultCompiledStep.receipts {progId pool : Pubkey} {c c' : Chain} {keys : List Pubkey}
    (step : VaultCompiledStep progId c c') (h : ReceiptEnumeration vaultReceiptLayout progId pool keys c) :
    ∃ keys', ReceiptEnumeration vaultReceiptLayout progId pool keys' c' := by
  cases step with
  | execute metas signers ix hCpi _ _ =>
    exact ⟨_, h.compiled PercolatorVault.dispatch metas signers ix hCpi⟩
  | external ext hne isOffCurve isProgPda allowedSigners run =>
    exact ⟨keys, h.external hne run⟩
  | frame accounts =>
    refine ⟨keys, h.topup ?_⟩
    intro k
    unfold isLiveReceiptFor
    rw [accounts]
inductive InsCompiledTrace (progId : Pubkey) : Chain → Chain → Prop where
  | refl (c : Chain) : InsCompiledTrace progId c c
  | snoc {c0 c1 c2 : Chain} : InsCompiledTrace progId c0 c1 → InsCompiledStep progId c1 c2 →
      InsCompiledTrace progId c0 c2
inductive VaultCompiledTrace (progId : Pubkey) : Chain → Chain → Prop where
  | refl (c : Chain) : VaultCompiledTrace progId c c
  | snoc {c0 c1 c2 : Chain} : VaultCompiledTrace progId c0 c1 → VaultCompiledStep progId c1 c2 →
      VaultCompiledTrace progId c0 c2
theorem ins_compiled_trace_complete {progId pool : Pubkey} {c c' : Chain} {keys : List Pubkey}
    (trace : InsCompiledTrace progId c c') (h : ReceiptEnumeration insReceiptLayout progId pool keys c) :
    ∃ keys', ReceiptEnumeration insReceiptLayout progId pool keys' c' := by
  induction trace with
  | refl => exact ⟨keys, h⟩
  | snoc _ step ih =>
    obtain ⟨ks, hks⟩ := ih
    exact step.receipts hks
theorem vault_compiled_trace_complete {progId vault : Pubkey} {c c' : Chain} {keys : List Pubkey}
    (trace : VaultCompiledTrace progId c c') (h : ReceiptEnumeration vaultReceiptLayout progId vault keys c) :
    ∃ keys', ReceiptEnumeration vaultReceiptLayout progId vault keys' c' := by
  induction trace with
  | refl => exact ⟨keys, h⟩
  | snoc _ step ih =>
    obtain ⟨ks, hks⟩ := ih
    exact step.receipts hks
theorem InsShareLedgerInv.dead_unique {progId pool : Pubkey} {keys : List Pubkey} {c : Chain}
    {dead dead' : Nat} (h : InsShareLedgerInv progId pool keys dead c)
    (h' : InsShareLedgerInv progId pool keys dead' c) : dead' = dead := by
  have ht := h.totalShares_eq
  have ht' := h'.totalShares_eq
  omega
/-- Complete duplicate-free receipt enumerations give the same sum, regardless of order. -/
theorem ReceiptEnumeration.sum_eq {layout : ReceiptLayout} {progId pool : Pubkey} {c : Chain}
    {keys keys' : List Pubkey} (a : ReceiptEnumeration layout progId pool keys c)
    (b : ReceiptEnumeration layout progId pool keys' c) (f : Pubkey → Nat) :
    (keys.map f).sum = (keys'.map f).sum := by
  have perm := (List.perm_ext_iff_of_nodup a.nodup b.nodup).mpr (fun k =>
    ⟨fun hk => b.complete k (a.sound k hk), fun hk => a.complete k (b.sound k hk)⟩)
  clear a b
  induction perm with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
  | swap x y xs =>
    simp only [List.map_cons, List.sum_cons]
    omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
/-- The exact dead amount is unique even when the receipt lists use different orders. -/
theorem InsShareLedgerInv.dead_unique_keys {progId pool : Pubkey} {keys keys' : List Pubkey} {c : Chain}
    {dead dead' : Nat} (h : InsShareLedgerInv progId pool keys dead c)
    (h' : InsShareLedgerInv progId pool keys' dead' c) : dead' = dead := by
  have sums := h.receipts.sum_eq h'.receipts (insSharesOf c)
  have total := h.totalShares_eq
  have total' := h'.totalShares_eq
  change insSharesSum c keys = insSharesSum c keys' at sums
  omega
theorem VaultShareLedgerInv.dead_unique {progId vault : Pubkey} {keys : List Pubkey} {c : Chain}
    {dead dead' : Nat} (h : VaultShareLedgerInv progId vault keys dead c)
    (h' : VaultShareLedgerInv progId vault keys dead' c) : dead' = dead := by
  have ht := h.totalShares_eq
  have ht' := h'.totalShares_eq
  omega
private def w64 (v : UInt64) : ByteArray :=
  ByteArray.mk #[u64Byte v 0, u64Byte v 1, u64Byte v 2, u64Byte v 3, u64Byte v 4, u64Byte v 5, u64Byte v 6, u64Byte v 7]
private def zeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)
private def pubBytes (k : Pubkey) : ByteArray := w64 k.w0 ++ w64 k.w1 ++ w64 k.w2 ++ w64 k.w3
def wk (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
private def wa (key owner : Pubkey) (data : ByteArray := .empty) (executable := false) : ChainAcct :=
  ⟨key, owner, 10000000, data, executable⟩
private def wchain (accounts : List ChainAcct) : Chain where
  accts := fun k => accounts.find? (fun a => a.key == k)
  keysConsistent := by
    intro k a ha
    have h := List.find?_some ha
    simpa only [beq_iff_eq] using h
private def tokenData (mint owner : Pubkey) (amount : UInt64) : ByteArray :=
  pubBytes mint ++ pubBytes owner ++ w64 amount ++ zeros 36 ++ ByteArray.mk #[1] ++ zeros 56
private def mintData : ByteArray := zeros 44 ++ ByteArray.mk #[6, 1] ++ zeros 36
def insuranceInitial : Chain := wchain [ wa (wk 201) (wk 203)
    (w64 MAGIC_INS_POOL.toUInt64 ++ w64 0 ++ w64 0 ++ pubBytes (wk 204) ++
      pubBytes (wk 205) ++ pubBytes (wk 206) ++ pubBytes (wk 208) ++ w64 100 ++ w64 0),
  wa (wk 202) (wk 203) (zeros 136), wa (wk 207) (wk 204), wa (wk 205) (wk 204)
    (w64 MAGIC_DEX.toUInt64 ++ pubBytes (wk 208) ++ pubBytes (wk 210) ++ zeros 64),
  wa (wk 206) (wk 204) (w64 MAGIC_MARKET.toUInt64 ++ w64 0 ++ pubBytes (wk 205) ++ zeros 320 ++
      pubBytes (wk 201) ++ zeros 64), wa (wk 209) splTokenProgId (tokenData (wk 208) (wk 207) 100000),
  wa (wk 208) splTokenProgId mintData, wa (wk 210) splTokenProgId (tokenData (wk 208) (wk 210) 0),
  wa splTokenProgId (wk 999) .empty true, wa (wk 204) (wk 999) .empty true]
def insuranceMetas : List TxAccMeta :=
  [⟨wk 201, true⟩, ⟨wk 202, true⟩, ⟨wk 207, false⟩, ⟨wk 205, true⟩,
    ⟨wk 206, true⟩, ⟨wk 209, true⟩, ⟨wk 208, false⟩, ⟨wk 210, true⟩, ⟨splTokenProgId, false⟩, ⟨wk 204, false⟩]
def depositIx : ByteArray := ByteArray.mk #[1] ++ w64 100000
private instance (mem : UInt64 → UInt8) (inv : CpiInvocation) : Decidable (isSplTokenV1Inv mem inv) := by
  unfold isSplTokenV1Inv
  infer_instance
private instance (mem : UInt64 → UInt8) (inv : CpiInvocation) : Decidable (isSystemProgInv mem inv) := by
  unfold isSystemProgInv
  infer_instance
private def canonicalCpi (mem : UInt64 → UInt8) (inv : CpiInvocation) : Bool :=
  decide (isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv)
private def externalIdentityCpi : VerifyCpiHandler := fun mem inv =>
  if canonicalCpi mem inv then defaultCpiHandler mem inv else (0, mem)
private theorem externalIdentityCpi_policy (progId : Pubkey) : CpiPolicyAgave progId externalIdentityCpi := by
  apply cpiPolicy_implies_cpiPolicyAgave
  constructor
  · intro mem inv h
    simp only [externalIdentityCpi, canonicalCpi, decide_eq_true h, ite_true]
  · intro mem mem' inv hns hny _ run
    have hn : ¬ (isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv) := not_or.mpr ⟨hns, hny⟩
    simp only [externalIdentityCpi, canonicalCpi, decide_eq_false hn, Bool.false_eq_true, ite_false] at run
    have hm := (Prod.mk.inj run).2
    subst mem'
    exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => Nat.le_refl _, fun _ _ _ _ => rfl⟩
private def insuranceAfter : Chain := executeChainTxnWithCpi insuranceInitial (wk 203)
  InsuranceModule.dispatch insuranceMetas [wk 202, wk 207] depositIx externalIdentityCpi
private def vaultInitial : Chain := wchain [ wa (wk 301) (wk 303)
    (w64 (MAGIC_PVAULT.toUInt64 + ((1 : UInt64) <<< 40)) ++ pubBytes (wk 304) ++ pubBytes (wk 305) ++
      pubBytes (wk 306) ++ pubBytes (wk 312) ++ w64 0 ++ w64 0 ++ w64 0 ++ w64 1000000 ++
      pubBytes (wk 311) ++ zeros 64 ++ w64 100 ++ zeros 32), wa (wk 302) (wk 303) (zeros 152), wa (wk 307) (wk 304),
  wa (wk 309) splTokenProgId (tokenData (wk 308) (wk 307) 1000000),
  wa (wk 305) (wk 304) (w64 MAGIC_DEX.toUInt64 ++ pubBytes (wk 308) ++ pubBytes (wk 310) ++ zeros 64),
  wa (wk 306) (wk 304)
    (w64 MAGIC_PORTFOLIO.toUInt64 ++ zeros 16 ++ pubBytes (wk 305) ++ pubBytes (wk 313) ++ zeros 888),
  wa (wk 308) splTokenProgId mintData, wa (wk 310) splTokenProgId (tokenData (wk 308) (wk 310) 0),
  wa (wk 312) splTokenProgId (tokenData (wk 308) (wk 313) 0), wa splTokenProgId (wk 999) .empty true,
  wa (wk 304) (wk 999) .empty true]
private def vaultMetas : List TxAccMeta :=
  [⟨wk 301, true⟩, ⟨wk 302, true⟩, ⟨wk 307, false⟩, ⟨wk 309, true⟩,
    ⟨wk 305, true⟩, ⟨wk 306, true⟩, ⟨wk 308, false⟩, ⟨wk 310, true⟩, ⟨splTokenProgId, false⟩, ⟨wk 304, false⟩]
def vaultAfter : Chain := executeChainTxnWithCpi vaultInitial (wk 303)
  PercolatorVault.dispatch vaultMetas [wk 302, wk 307] (ByteArray.mk #[2] ++ w64 1000000) externalIdentityCpi
theorem insurance_bounds :
    AgaveTxBounds insuranceInitial insuranceMetas [wk 202, wk 207] depositIx := by
  unfold AgaveTxBounds
  decide +kernel
/-- The concrete insurance fixture is a live virgin pool with no live receipts. -/
theorem insurance_initial_ledger : InsShareLedgerInv (wk 203) (wk 201) [] 0 insuranceInitial := by
  have empty : ∀ k, ¬ InsRecBound (wk 203) (wk 201) insuranceInitial k := by
    intro k
    rintro ⟨a, lookup, owner, size, magic, _⟩
    have member := List.mem_of_find?_eq_some lookup
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h | h | h | h | h
    all_goals
      subst a
      revert owner size magic
      decide +kernel
  refine ⟨⟨List.nodup_nil, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    cases hk
  · intro k hk
    exact False.elim (empty k hk)
  · exact ⟨insuranceInitial.acctOrEmpty (wk 201), rfl⟩
  · decide +kernel
  · refine ⟨insuranceInitial.acctOrEmpty (wk 201), rfl, ?_, ?_, ?_⟩
    all_goals decide +kernel
  · decide +kernel
  · exact Or.inl ⟨rfl, by decide +kernel⟩
  · intro k hk
    cases hk
  · intro k hk
    cases hk
private theorem vault_bounds : AgaveTxBounds vaultInitial vaultMetas [wk 302, wk 307]
    (ByteArray.mk #[2] ++ w64 1000000) := by
  unfold AgaveTxBounds
  decide +kernel
/-- Successful compiled insurance deposit with a policy-compliant identity external callee.
    The insurance handler, serializer, and writable-account commit all execute concretely.
    This callback models an external callee and does not execute the Core token transfer. -/
theorem ins_compiled_deposit_witness : InsCompiledStep (wk 203) insuranceInitial insuranceAfter :=
  .execute insuranceInitial insuranceMetas [wk 202, wk 207] depositIx externalIdentityCpi
    insurance_bounds (externalIdentityCpi_policy _)
/-- The vault witness executes the real vault handler with the same explicit CPI abstraction. -/
theorem vault_compiled_deposit_witness : VaultCompiledStep (wk 303) vaultInitial vaultAfter :=
  .execute vaultInitial vaultMetas [wk 302, wk 307] (ByteArray.mk #[2] ++ w64 1000000)
    externalIdentityCpi vault_bounds (externalIdentityCpi_policy _)
private theorem insurance_deposit_readbacks : insTotalShares insuranceAfter (wk 201) = 100000 ∧
      insSharesOf insuranceAfter (wk 202) = 99000 ∧ insPendingOf insuranceAfter (wk 202) = 0 := by
  decide +kernel
theorem vault_deposit_readbacks :
    vaultTotalShares vaultAfter (wk 301) = 1000000 ∧ vaultSharesOf vaultAfter (wk 302) = 999000 ∧
      vaultTotalPendingShares vaultAfter (wk 301) = 0 ∧ vaultPendingOf vaultAfter (wk 302) = 0 := by
  decide +kernel
private theorem ins_share_ledger_of_readbacks (c : Chain) (pool rec : Pubkey) (ht : insTotalShares c pool = 100000)
    (hs : insSharesOf c rec = 99000) (hp : insPendingOf c rec = 0) :
    insTotalShares c pool = insSharesSum c [rec] + DEAD_INS_SHARES.toNat ∧ insPendingSum c [rec] = 0 := by
  simp only [insSharesSum, insPendingSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [ht, hs, hp]
  decide
theorem vault_share_ledger_of_readbacks (c : Chain) (vault rec : Pubkey)
    (ht : vaultTotalShares c vault = 1000000) (hs : vaultSharesOf c rec = 999000)
    (htp : vaultTotalPendingShares c vault = 0) (hp : vaultPendingOf c rec = 0) :
    vaultTotalShares c vault = vaultSharesSum c [rec] + DEAD_PV_SHARES.toNat ∧
      vaultTotalPendingShares c vault = vaultPendingSum c [rec] := by
  simp only [vaultSharesSum, vaultPendingSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [ht, hs, htp, hp]
  decide
/-- Exact clean-first-deposit supply and pending readbacks, computed from the compiled insurance execution. -/
theorem ins_share_ledger_witness :
    insTotalShares insuranceAfter (wk 201) = insSharesSum insuranceAfter [wk 202] + DEAD_INS_SHARES.toNat ∧
      insPendingSum insuranceAfter [wk 202] = 0 :=
  let ⟨ht, hs, hp⟩ := insurance_deposit_readbacks
  ins_share_ledger_of_readbacks insuranceAfter (wk 201) (wk 202) ht hs hp
end Percolator.Verify.AbstractShareLedgerTrace
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerTrace."
