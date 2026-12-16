import Percolator.Verify.AbstractShareLedgerVaultDepositC
namespace Percolator.Verify.AbstractShareLedgerVaultDeposit
open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerVault
open Percolator.Verify.AbstractShareLedgerVaultOps LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.LinkedCpiAuto (SwapCpiFree)
theorem deposit_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : DepositAccounts} (bounds : AgaveTxBounds c metas signers ix)
    (admission : DepositAdmission a ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi)) :
    ∃ b : TxSlotBundle c metas signers ix progId 10, DepositSlots b a := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  have parsedEq := (SvmStep.ok.inj (valid.parseIxOnly_valid.symm.trans admission.parsed)).1
  have countEq := congrArg Prod.fst parsedEq
  dsimp only at countEq
  have count : 10 ≤ metas.length := by
    have lower := admission.count
    rw [← countEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64] at lower
    simpa only [txAccSpecs_length] using lower
  let b : TxSlotBundle c metas signers ix progId 10 := mkCanonBundle bounds count
  have step {i : Nat} (hi : i < 10) {cur nxt : AccountView} (hcur : cur = b.slotPtr i)
      (hnc : AccountView.nextCursor cur (serializeTxWithCpi c metas signers ix progId hCpi) =
        .ok nxt (serializeTxWithCpi c metas signers ix progId hCpi)) : nxt = b.slotPtr (i + 1) := by
    rw [hcur] at hnc
    exact (SvmStep.ok.inj ((b.nextCursor_at_cpi hCpi (i := i) (by omega)).symm.trans hnc)).1.symm
  have e0 : a.vault = b.slotPtr 0 := (congrArg (fun r => r.2.1) parsedEq).symm
  have ep : a.progId = b.progIdPtr := (congrArg (fun r => r.2.2.2) parsedEq).symm
  obtain ⟨_, _, c0, c1, c2, c3, c4, c5, c6, c7, c8, canonical, _⟩ := admission
  have e1 := step (by omega) e0 c0
  have e2 := step (by omega) e1 c1
  have e3 := step (by omega) e2 c2
  have e4 := step (by omega) e3 c3
  have e5 := step (by omega) e4 c4
  have e6 := step (by omega) e5 c5
  have e7 := step (by omega) e6 c6
  have e8 := step (by omega) e7 c7
  have e9 := step (by omega) e8 c8
  refine ⟨b, fun i => ?_, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, ep⟩
  have member : b.slotPtr i.val ∈ [a.vault, a.receipt, a.depositor, a.depositorTok, a.dex,
      a.vaultPfl, a.mint, a.dexVault, a.tokProg, a.percProg] := by
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]
    rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
        i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9)
      with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
    all_goals simp only [eq, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]
  have nd := nonDup_of_marker_on_validInput valid
    (Nat.lt_of_lt_of_le i.isLt (txAccSpecs_length c metas signers ▸ count)) (canonical _ member)
  simpa only [b, mkCanonBundle, Bool.not_eq_true'] using nd
theorem deposit_pre_slots_avoid {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} (b : TxSlotBundle c metas signers ix progId 10)
    (poolCanonical : b.nonDup 0 = true) (receiptCanonical : b.nonDup 1 = true)
    (poolSize : PvOff.size.toNat ≤ (b.acct 0).data.size) (receiptSize : PvRecOff.size.toNat ≤ (b.acct 1).data.size) :
    AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.key 0 ∨ k = b.key 1)
      (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨
        inSpan (b.dataPtr 1) PvRecOff.size x) := by
  have avoid : AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.key 0 ∨ k = b.key 1)
      (b.inDirtyDataSlots [0, 1]) := by
    apply AgaveAuto.SlotsAvoid.of_dirtyDataSlots
    intro i member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with eq | eq
    · exact Or.inl (congrArg b.key (Fin.ext eq))
    · exact Or.inr (congrArg b.key (Fin.ext eq))
  refine avoid.mono fun x hit => hit.elim
    (fun pool => ⟨0, by simp, poolCanonical, pool.1, Nat.lt_of_lt_of_le pool.2
      (Nat.add_le_add_left (Nat.le_trans poolSize (Nat.le_add_right _ _)) _)⟩)
    (fun receipt => ⟨1, by simp, receiptCanonical, receipt.1, Nat.lt_of_lt_of_le receipt.2
      (Nat.add_le_add_left (Nat.le_trans receiptSize (Nat.le_add_right _ _)) _)⟩)
/-- Committing the pre-CPI writes frames every other account, including unparsed suffix accounts. -/
theorem deposit_pre_commit_frame {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {b : TxSlotBundle c metas signers ix progId 10} {initial written : SvmState}
    (poolCanonical : b.nonDup 0 = true) (receiptCanonical : b.nonDup 1 = true)
    (poolSize : PvOff.size.toNat ≤ (b.acct 0).data.size) (receiptSize : PvRecOff.size.toNat ≤ (b.acct 1).data.size)
    (pre : initial.mem = (serializeTx c metas signers ix progId).mem)
    (frame : MemStackOr initial written (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨
      inSpan (b.dataPtr 1) PvRecOff.size x)) : AgaveAuto.AccountFrame c (commitTx c metas signers written)
      (fun k => k = b.key 0 ∨ k = b.key 1) :=
  AgaveAuto.accountFrame_of_avoid b.hB pre frame
    (deposit_pre_slots_avoid b poolCanonical receiptCanonical poolSize receiptSize)
theorem deposit_cpi_commit_zero {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo} (nd : b.nonDup j = true)
    (header : AccMemUnchanged b.sPre s (b.slotPtr j.val) 88) (env : CpiAgaveStrict progId s.cpiHandler)
    (run : CpiStep call 0 s t) (reject : defaultCpiHandler s.mem (call.inv s) = (1, s.mem))
    (member : info ∈ (call.inv s).infos) (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (ownerPtr : info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val))
    (lamportsPtr : info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset)
    (dataPtr : info.dataPtr = b.dataPtr j.val) (dataLen : info.dataLen = UInt64.ofNat (b.acct j).data.size)
    (foreign : (b.acct j).owner ≠ progId)
    {a : ChainAcct} (lookup : (commitTx c metas signers t).accts (b.key j) = some a)
    (owner : a.owner = progId) : byteArrayReadU32 a.data 0 = 0 := by
  have ok := CpiInvokeAuto.signedCall_of_run run
  have canonical := vault_rejected_cpi_external env reject ok.success
  exact external_cpi_commit_zero_shared b j env ok canonical.2 canonical.1
    nd member writable owned ownerPtr lamportsPtr dataPtr dataLen header foreign lookup owner
private theorem scf_margin (eff oi raw mark bps floor : UInt64) :
    LinkedCpiAuto.SwapCpiFree (pvComputeMarginWithAdlFloor eff oi raw mark bps floor) := by
  unfold pvComputeMarginWithAdlFloor
  exact LinkedCpiAuto.SwapCpiFree.ite _ (fun _ => LinkedCpiAuto.SwapCpiFree.solanaPure _) fun _ =>
    LinkedCpiAuto.SwapCpiFree.bind (LinkedCpiAuto.SwapCpiFree.mulDiv64Ceil _ _ _) fun _ =>
    LinkedCpiAuto.SwapCpiFree.bind (LinkedCpiAuto.SwapCpiFree.mulDiv64Ceil _ _ _) fun _ =>
    LinkedCpiAuto.SwapCpiFree.bind (LinkedCpiAuto.SwapCpiFree.checkedAdd64 _ _) fun _ =>
      LinkedCpiAuto.SwapCpiFree.solanaPure _
private theorem deposit_ceil_step {β : Type} {f : UInt64 → SolanaM β} {r : β} {a b d : UInt64} {s t : SvmState}
    (run : (Math.mulDiv64Ceil a b d >>= f) s = .ok r t) :
    ∃ q u, Math.mulDiv64Ceil a b d s = .ok q u ∧ DepositCfg s u ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨q, u, head, (LinkedCpiAuto.SwapCpiFree.mulDiv64Ceil a b d).preserves_cfg head, tail⟩
private theorem deposit_margin_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {eff oi raw mark bps floor : UInt64} {s t : SvmState}
    (run : (pvComputeMarginWithAdlFloor eff oi raw mark bps floor >>= f) s = .ok r t) :
    ∃ q u, pvComputeMarginWithAdlFloor eff oi raw mark bps floor s = .ok q u ∧ DepositCfg s u ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨q, u, head, (scf_margin eff oi raw mark bps floor).preserves_cfg head, tail⟩
private theorem u64_sub1_lt {x : UInt64} (h : x > 0) : (x - 1).toNat < x.toNat := by
  have pos : 0 < x.toNat := UInt64.lt_iff_toNat_lt.mp h
  rw [u64_sub_toNat_noWrap (by
    change 1 ≤ x.toNat
    omega)]
  change x.toNat - 1 < x.toNat
  omega
private theorem u64_add1_sub_lt {idx lim : UInt64} (h : idx < lim) (hl : lim.toNat < 2 ^ 64) :
    lim.toNat - (idx + 1).toNat < lim.toNat - idx.toNat := by
  have less : idx.toNat < lim.toNat := UInt64.lt_iff_toNat_lt.mp h
  rw [u64_add_toNat_noWrap (by
    change idx.toNat + 1 < 2 ^ 64
    omega)]
  change lim.toNat - (idx.toNat + 1) < lim.toNat - idx.toNat
  omega
private theorem deposit_market_config {mkt lp perc slot rem : UInt64} {mode : UInt8} {s t : SvmState}
    (run : verifyLegMarketEntryKLoop mkt lp perc slot rem mode s = .ok () t) : DepositCfg s t := by
  unfold verifyLegMarketEntryKLoop at run
  svm_symexec +split run using [PercolatorVault.requireNonDup, deposit_ceil_step, deposit_margin_step]
  all_goals
    first
    | exact deposit_market_config run
    | cases run
    | simp_all only [DepositCfg, and_self]
termination_by rem.toNat
decreasing_by exact u64_sub1_lt (by assumption)
private theorem deposit_market_step {β : Type} {f : Unit → SolanaM β} {r : β}
    {mkt lp perc slot rem : UInt64} {mode : UInt8} {s t : SvmState}
    (run : (verifyLegMarketEntryKLoop mkt lp perc slot rem mode >>= f) s = .ok r t) :
    ∃ u, verifyLegMarketEntryKLoop mkt lp perc slot rem mode s = .ok () u ∧ DepositCfg s u ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨u, head, deposit_market_config head, tail⟩
private theorem deposit_scan_config {data ctx slot idx acc q : UInt64} {mode : UInt8} {s t : SvmState}
    (run : scanPvPflPosPnlLoop data ctx slot idx acc mode s = .ok q t) : DepositCfg s t := by
  unfold scanPvPflPosPnlLoop at run
  svm_symexec +split run using [deposit_market_step]
  all_goals
    first
    | subst t
      exact ⟨rfl, rfl⟩
    | have tail := deposit_scan_config run
      simp_all only [DepositCfg, and_self]
termination_by MAX_LEGS.toNat - idx.toNat
decreasing_by all_goals exact u64_add1_sub_lt (by assumption) (by decide)
private theorem deposit_scan_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {data ctx slot idx acc : UInt64} {mode : UInt8} {s t : SvmState}
    (run : (scanPvPflPosPnlLoop data ctx slot idx acc mode >>= f) s = .ok r t) :
    ∃ q u, scanPvPflPosPnlLoop data ctx slot idx acc mode s = .ok q u ∧ DepositCfg s u ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨q, u, head, deposit_scan_config head, tail⟩
theorem deposit_nav_config {data ctx slot : UInt64} {pfl perc : AccountView} {mode : UInt8}
    {s t : SvmState} {q : UInt64 × UInt64}
    (run : loadFreshPvNav data pfl perc ctx slot mode s = .ok q t) : DepositCfg s t := by
  unfold loadFreshPvNav at run
  svm_symexec run using [deposit_scan_step]
  assumption
private theorem deposit_pair_config {vData ammData : Ptr} {perc market feed : AccountView}
    {slot ts : UInt64} {isWithdraw : Bool} {s t : SvmState}
    (run : pvDepositPairAligned vData ammData perc market feed slot ts isWithdraw s = .ok () t) : DepositCfg s t := by
  haveI : ∀ d mid i n, SvmPeel.PureOp (OracleAmmMatcher.findAmmMarketSlotLoop d mid i n) :=
    fun d mid i n => ⟨Percolator.Verify.TypedOracleAmmSpecs.pure_findAmmMarketSlotLoop d mid i n⟩
  haveI : ∀ feed a b c ft p q m cs ct,
      SvmPeel.PureOp (OracleAdapter.parseOracleFeed feed a b c ft p q m cs ct) :=
    fun feed a b c ft p q m cs ct => ⟨deposit_parse_feed_pure feed a b c ft p q m cs ct⟩
  unfold pvDepositPairAligned at run
  svm_symexec +split run using [PercolatorVault.requireNonDup, deposit_mul_step]
  all_goals
    first
    | assumption
    | subst t
      exact ⟨rfl, rfl⟩
private theorem deposit_pair_config_step {β : Type} {f : Unit → SolanaM β} {r : β}
    {vData ammData : Ptr} {perc market feed : AccountView} {slot ts : UInt64} {isWithdraw : Bool} {s t : SvmState}
    (run : (pvDepositPairAligned vData ammData perc market feed slot ts isWithdraw >>= f) s = .ok r t) :
    ∃ u, pvDepositPairAligned vData ammData perc market feed slot ts isWithdraw s = .ok () u ∧
      DepositCfg s u ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨u, head, deposit_pair_config head, tail⟩
theorem deposit_pairs_config {vData ammData : Ptr} {perc : AccountView}
    {mc fc rem slot ts : UInt64} {isWithdraw : Bool} {s t : SvmState}
    (run : pvDepositPairsLoop vData ammData perc mc fc rem slot ts isWithdraw s = .ok () t) : DepositCfg s t := by
  unfold pvDepositPairsLoop at run
  svm_symexec +split run using [deposit_pair_config_step]
  · have tail := deposit_pairs_config run
    simp_all only [DepositCfg, and_self]
  · subst t
    exact ⟨rfl, rfl⟩
termination_by rem.toNat
decreasing_by exact u64_sub1_lt (by assumption)
def depositInit (a : DepositAccounts) (magic : UInt32) : SolanaM Unit := do
  if magic == 0 then
    SolanaM.require (← AccountView.isSigner a.receipt) Err.missingRequiredSignature
    CPI.zeroWords a.receipt.dataPtr 0 (PvRecOff.size >>> 3)
    storeU32 a.receipt.dataPtr PvRecOff.magic MAGIC_PVREC
    pubkeyCopy (a.receipt.dataPtr + PvRecOff.vault) a.vault.keyPtr
    pubkeyCopy (a.receipt.dataPtr + PvRecOff.owner) a.depositor.keyPtr
  else
    SolanaM.require (magic == MAGIC_PVREC) PErr.invalidMagic
    SolanaM.require (← pubkeyEq (a.receipt.dataPtr + PvRecOff.vault) a.vault.keyPtr) VErr.vaultMismatch
    SolanaM.require (← pubkeyEq (a.receipt.dataPtr + PvRecOff.owner) a.depositor.keyPtr) PErr.ownerMismatch
def depositPrefix (a : DepositAccounts) (amount : UInt64) : SolanaM (UInt64 × UInt64 × UInt64) := do
  let minOut ← OracleAmmMatcher.ammOptIxU64 a.ix 17 9
  let slot ← PercolatorVault.getClockSlot
  let count ← pvDepositMktCount a.vault.dataPtr a.vaultPfl a.n
  let start ← if count > 0 then AccountView.nextCursor a.percProg else pure 0
  let ctx ← stackAlloc 24
  storeU64 ctx 0 start
  storeU64 ctx 8 a.percProg.keyPtr
  storeU64 ctx 16 count
  let (capital, nav) ← loadFreshPvNav a.vault.dataPtr a.vaultPfl a.percProg ctx slot 1
  pvCheckDepositSpotAligned a.vault.dataPtr a.vaultPfl a.percProg ctx
  SolanaM.require (nav == capital) PErr.nonzeroState
  let cap ← loadU64 a.vault.dataPtr PvOff.depositCap
  let post ← checkedAdd64 nav amount
  if cap > 0 then SolanaM.require (post <= cap) VErr.capExceeded
  pure (minOut, slot, nav)
def depositTable (a : DepositAccounts) : SolanaM Ptr := do
  let accs ← stackAlloc 56
  storeU64 accs 0 a.dex
  storeU64 accs 8 a.vaultPfl
  storeU64 accs 16 a.depositor
  storeU64 accs 24 a.depositorTok
  storeU64 accs 32 a.mint
  storeU64 accs 40 a.dexVault
  storeU64 accs 48 a.tokProg
  pure accs
theorem deposit_bind_ite {α β : Type} (p : Prop) [Decidable p] (left right : SolanaM α) (f : α → SolanaM β) :
    ((if p then left else right) >>= f) = if p then left >>= f else right >>= f := by
  by_cases h : p
  · simp only [h, ite_true]
  · simp only [h, ite_false]
theorem deposit_body_split {a : DepositAccounts} {amount : UInt64} {magic : UInt32}
    {s t : SvmState} (run : depositBody a amount magic s = .ok () t) :
    ∃ initialized preState priced written staged minOut slot nav minted total accs,
      depositInit a magic s = .ok () initialized ∧
      depositPrefix a amount initialized = .ok (minOut, slot, nav) preState ∧
      depositPricing a.vault.dataPtr amount (preState.readU64 (a.vault.dataPtr + PvOff.totalShares))
        nav preState = .ok (minted, total) priced ∧
      pvApplyDepositReceipt a.receipt.dataPtr a.vault.dataPtr (magic != 0) slot amount minted total
        priced = .ok () written ∧ depositTable a written = .ok accs staged ∧
      cpiVaultTransfer7 a.percProg accs IxOp.depositCollateral amount 0 0 0 0 0 staged = .ok () t := by
  have grouped : (do
    depositInit a magic
    let (minOut, slot, nav) ← depositPrefix a amount
    let total ← loadU64 a.vault.dataPtr PvOff.totalShares
    let (minted, total') ← depositPricing a.vault.dataPtr amount total nav
    SolanaM.require (minted >= minOut) VErr.minSharesNotMet
    pvApplyDepositReceipt a.receipt.dataPtr a.vault.dataPtr (magic != 0) slot amount minted total'
    let accs ← depositTable a
    cpiVaultTransfer7 a.percProg accs IxOp.depositCollateral amount 0 0 0 0 0) s = .ok () t := by
    simpa only [depositBody, depositInit, depositPrefix, depositPricing, depositTable,
      bind_assoc, deposit_bind_ite, pure_bind] using run
  clear run
  obtain ⟨⟨⟩, initialized, init, run⟩ := (bind_ok_iff ..).mp grouped
  obtain ⟨⟨minOut, slot, nav⟩, preState, pre, run⟩ := (bind_ok_iff ..).mp run
  dsimp only at run
  rw [Percolator.Verify.AbstractVaultWithdrawCpi.bind_loadU64_eq] at run
  obtain ⟨⟨minted, total⟩, priced, price, run⟩ := (bind_ok_iff ..).mp run
  dsimp only at run
  svm_symexec run
  obtain ⟨⟨⟩, written, write, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨accs, staged, table, cpi⟩ := (bind_ok_iff ..).mp run
  exact ⟨initialized, preState, priced, written, staged, minOut, slot, nav, minted, total, accs,
    init, pre, price, write, table, cpi⟩
theorem deposit_clock_config {p rc : UInt64} {s t : SvmState} (run : sysGetClock p s = .ok rc t) : DepositCfg s t :=
  (SwapCpiFree.sysGetClock p).preserves_cfg run
end Percolator.Verify.AbstractShareLedgerVaultDeposit
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultDeposit."
