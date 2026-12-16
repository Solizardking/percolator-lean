import Percolator.Verify.TypedShareLedgerVaultOps

/-!
Deposit accounting and execution building blocks for the compiled vault handler, opcode 2.

The compiled handler-to-commit bridge preserves receipt enumeration, exact share accounting,
and aggregate pending shares under the strict Agave CPI environment. Bootstrap reserves the
actual pre-deposit NAV plus DEAD_PV_SHARES, and every failed handler rolls back atomically.
-/

namespace Percolator.Verify.TypedShareLedgerVaultDeposit

open LeanSVM LeanSVM.Verify Percolator
open Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedShareLedgerVaultOps
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.LinkedCpiAuto (SwapCpiFree)

def depositKeys (rec : Pubkey) (keys : List Pubkey) : List Pubkey :=
  if rec ∈ keys then keys else rec :: keys

/-- Creating or topping up one receipt has the same enumeration update. -/
theorem deposit_receipts {progId pool rec : Pubkey} {c c' : Chain} {keys : List Pubkey}
    (receipts : ReceiptEnumeration vaultReceiptLayout progId pool keys c)
    (created : VaultRecBound progId pool c' rec)
    (others : ∀ k, k ≠ rec → (VaultRecBound progId pool c' k ↔ VaultRecBound progId pool c k)) :
    ReceiptEnumeration vaultReceiptLayout progId pool (depositKeys rec keys) c' := by
  unfold depositKeys
  split
  · rename_i member
    apply receipts.topup
    intro k
    by_cases eq : k = rec
    · subst k
      exact iff_of_true created (receipts.sound rec member)
    · exact others k eq
  · rename_i fresh
    exact receipts.fresh fresh created others


private theorem deposit_sum_eq (f : Chain → Pubkey → Nat) {c c' : Chain} {keys : List Pubkey}
    {rec : Pubkey} {delta : Nat} (nodup : keys.Nodup)
    (changed : f c' rec = (if rec ∈ keys then f c rec else 0) + delta)
    (others : ∀ k ∈ keys, k ≠ rec → f c' k = f c k) :
    ((depositKeys rec keys).map (f c')).sum = (keys.map (f c)).sum + delta := by
  unfold depositKeys
  split
  · rename_i member
    have replace := sumMap_replace nodup member others
    rw [ite_eq_left member] at changed
    omega
  · rename_i fresh
    rw [ite_eq_right fresh, Nat.zero_add] at changed
    have same := sumMap_congr (fun k member => others k member (fun eq => fresh (eq ▸ member)))
    change f c' rec + (keys.map (f c')).sum = (keys.map (f c)).sum + delta
    omega

/-- The sum update uses one key list for fresh receipts, top-ups, and virgin deposits. -/
theorem deposit_share_sum {c c' : Chain} {keys : List Pubkey} {rec : Pubkey} {minted : Nat}
    (nodup : keys.Nodup)
    (changed : vaultSharesOf c' rec = (if rec ∈ keys then vaultSharesOf c rec else 0) + minted)
    (others : ∀ k ∈ keys, k ≠ rec → vaultSharesOf c' k = vaultSharesOf c k) :
    vaultSharesSum c' (depositKeys rec keys) = vaultSharesSum c keys + minted :=
  deposit_sum_eq vaultSharesOf nodup changed others

/-- Pending requests survive top-ups and contribute zero on a newly initialized receipt. -/
theorem deposit_pending_sum {c c' : Chain} {keys : List Pubkey} {rec : Pubkey}
    (nodup : keys.Nodup)
    (pending : vaultPendingOf c' rec = if rec ∈ keys then vaultPendingOf c rec else 0)
    (others : ∀ k ∈ keys, k ≠ rec → vaultPendingOf c' k = vaultPendingOf c k) :
    vaultPendingSum c' (depositKeys rec keys) = vaultPendingSum c keys := by
  have eq := deposit_sum_eq vaultPendingOf (delta := 0) nodup
    (by simpa only [Nat.add_zero] using pending) others
  change (List.map (vaultPendingOf c') (depositKeys rec keys)).sum =
    (List.map (vaultPendingOf c) keys).sum
  omega

/-- Deposit readbacks preserve the ledger, including pre-existing zero-share receipts at zero supply. -/
theorem vault_deposit_ledger {progId pool rec : Pubkey} {c c' : Chain} {keys : List Pubkey}
    {dead minted nav amount : Nat}
    (inv : VaultShareLedgerInv progId pool keys dead c)
    (live : isLiveVault progId c' pool)
    (created : VaultRecBound progId pool c' rec)
    (identity : ∀ k, k ≠ rec → (VaultRecBound progId pool c' k ↔ VaultRecBound progId pool c k))
    (changed : vaultSharesOf c' rec = (if rec ∈ keys then vaultSharesOf c rec else 0) + minted)
    (shares : ∀ k ∈ keys, k ≠ rec → vaultSharesOf c' k = vaultSharesOf c k)
    (pending : vaultPendingOf c' rec = if rec ∈ keys then vaultPendingOf c rec else 0)
    (pendingOthers : ∀ k ∈ keys, k ≠ rec → vaultPendingOf c' k = vaultPendingOf c k)
    (pendingTotal : vaultTotalPendingShares c' pool = vaultTotalPendingShares c pool)
    (pricing : (vaultTotalShares c pool = 0 ∧ DEAD_PV_SHARES.toNat < amount ∧
        minted = amount - DEAD_PV_SHARES.toNat ∧ vaultTotalShares c' pool = nav + amount) ∨
      (0 < vaultTotalShares c pool ∧ vaultTotalShares c' pool = vaultTotalShares c pool + minted)) :
    ∃ dead', VaultShareLedgerInv progId pool (depositKeys rec keys) dead' c' ∧
      (dead = 0 ∨ dead' = dead) ∧
      dead' = deadAfterDeposit DEAD_PV_SHARES.toNat (vaultTotalShares c pool) nav dead := by
  have pendingSum := deposit_pending_sum inv.receipts.nodup pending pendingOthers
  have oldSum := inv.totalShares_eq
  have enumeration := deposit_receipts inv.receipts created identity
  have sum := deposit_share_sum inv.receipts.nodup changed shares
  obtain ⟨dead', total, phase, fixed, exactDead⟩ : ∃ dead',
      vaultTotalShares c' pool = vaultSharesSum c' (depositKeys rec keys) + dead' ∧
      DeadPhase DEAD_PV_SHARES.toNat (vaultTotalShares c' pool) dead' ∧
      (dead = 0 ∨ dead' = dead) ∧
      dead' = deadAfterDeposit DEAD_PV_SHARES.toNat (vaultTotalShares c pool) nav dead := by
    rcases pricing with virgin | later
    · exact ⟨nav + DEAD_PV_SHARES.toNat, by omega, Or.inr (by omega), Or.inl (by omega),
        by simp only [deadAfterDeposit, virgin.1, ite_true]⟩
    · exact ⟨dead, by omega, Or.inr (deadPhase_supply_positive inv.phase later.1), Or.inr rfl,
        (deadAfterDeposit_later (by omega)).symm⟩
  have ⟨a, post, owner, _⟩ := live
  refine ⟨dead', ⟨enumeration, ⟨a, post⟩, by rwa [AgaveAuto.acctOrEmpty_eq_of_lookup post], live, total, phase,
    by rw [pendingTotal, inv.totalPendingShares_eq, pendingSum], fun k member => ?_⟩, fixed, exactDead⟩
  by_cases eq : k = rec
  · subst k
    rw [changed, pending]
    split
    · exact Nat.le_trans (inv.pending_le rec ‹_›) (Nat.le_add_right _ _)
    · exact Nat.zero_le _
  · have old : k ∈ keys := by
      unfold depositKeys at member
      split at member
      · exact member
      · exact (List.mem_cons.mp member).resolve_left eq
    rw [shares k old eq, pendingOthers k old eq]
    exact inv.pending_le k old

/-- Bootstrap reserves the pre-existing NAV as well as the permanent minimum shares. -/
theorem vault_deposit_first_exact_dead {progId vault : Pubkey} {c post : Chain}
    {keys keys' : List Pubkey} {dead dead' nav amount minted : Nat}
    (inv : VaultShareLedgerInv progId vault keys dead c)
    (after : VaultShareLedgerInv progId vault keys' dead' post)
    (first : vaultTotalShares c vault = 0)
    (amount_gt : DEAD_PV_SHARES.toNat < amount)
    (mint : minted = amount - DEAD_PV_SHARES.toNat)
    (receiptSum : vaultSharesSum post keys' = vaultSharesSum c keys + minted)
    (price : vaultTotalShares post vault = nav + amount) :
    dead = 0 ∧ dead' = nav + DEAD_PV_SHARES.toNat := by
  have beforeTotal := inv.totalShares_eq
  have afterTotal := after.totalShares_eq
  omega

/-- A clean bootstrap has exactly 1000 permanently unowned shares. -/
theorem vault_deposit_zero_nav_exact_dead {dead' nav : Nat}
    (exactDead : dead' = nav + DEAD_PV_SHARES.toNat) (zeroNav : nav = 0) :
    dead' = DEAD_PV_SHARES.toNat ∧ dead' = 1000 := by
  have minimum : DEAD_PV_SHARES.toNat = 1000 := by decide
  omega

private theorem deposit_apply_all {rData vData : Ptr} {existing : Bool}
    {curSlot amount minted total : UInt64} {s t : SvmState}
    (receiptSpan : SpanValid rData PvRecOff.size) (vaultSpan : SpanValid vData PvOff.size)
    (separate : spansDisjoint rData PvRecOff.size vData PvOff.size)
    (run : pvApplyDepositReceipt rData vData existing curSlot amount minted total s = .ok () t) :
    (MemStackOr s t (fun x => inSpan rData PvRecOff.size x ∨ inSpan vData PvOff.size x) ∧
      (t.readU64 (rData + PvRecOff.shares)).toNat =
        (s.readU64 (rData + PvRecOff.shares)).toNat + minted.toNat ∧
      t.readU64 (vData + PvOff.totalShares) = total ∧
      t.readU64 (rData + PvRecOff.pendingWithdrawShares) =
        s.readU64 (rData + PvRecOff.pendingWithdrawShares) ∧
      t.readU64 (vData + PvOff.totalPendingShares) = s.readU64 (vData + PvOff.totalPendingShares) ∧
      t.readU32 (rData + PvRecOff.magic) = s.readU32 (rData + PvRecOff.magic) ∧
      readPubkey t (rData + PvRecOff.vault) = readPubkey s (rData + PvRecOff.vault)) ∧
      t.readU32 (vData + PvOff.magic) = s.readU32 (vData + PvOff.magic) ∧
      t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  have effects := Percolator.Verify.TypedVaultAmmRewards.compiled_pv_applyDeposit_effects
    receiptSpan vaultSpan separate run
  have lw64 (w : SvmState) (p v : Ptr) : (w.writeU64 p v).linkedCalleeProgs = w.linkedCalleeProgs := rfl
  unfold pvApplyDepositReceipt at run
  svm_symexec +split run using [accruePvReceipt]
  all_goals
    refine ⟨⟨by svm_pres_close, effects.1, effects.2.2.2.1, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    all_goals first | svm_pres_close | simp only [writeU64_stackSp, writeU64_cpiHandler, lw64]

/-- The compiled receipt update leaves both queue words exact, including the aggregate word. -/
theorem deposit_apply_fields {rData vData : Ptr} {existing : Bool}
    {curSlot amount minted total : UInt64} {s t : SvmState}
    (receiptSpan : SpanValid rData PvRecOff.size) (vaultSpan : SpanValid vData PvOff.size)
    (separate : spansDisjoint rData PvRecOff.size vData PvOff.size)
    (run : pvApplyDepositReceipt rData vData existing curSlot amount minted total s = .ok () t) :
    MemStackOr s t (fun x => inSpan rData PvRecOff.size x ∨ inSpan vData PvOff.size x) ∧
      (t.readU64 (rData + PvRecOff.shares)).toNat =
        (s.readU64 (rData + PvRecOff.shares)).toNat + minted.toNat ∧
      t.readU64 (vData + PvOff.totalShares) = total ∧
      t.readU64 (rData + PvRecOff.pendingWithdrawShares) =
        s.readU64 (rData + PvRecOff.pendingWithdrawShares) ∧
      t.readU64 (vData + PvOff.totalPendingShares) = s.readU64 (vData + PvOff.totalPendingShares) ∧
      t.readU32 (rData + PvRecOff.magic) = s.readU32 (rData + PvRecOff.magic) ∧
      readPubkey t (rData + PvRecOff.vault) = readPubkey s (rData + PvRecOff.vault) :=
  (deposit_apply_all receiptSpan vaultSpan separate run).1

/-- The pricing program is the two-arm expression in `handleDepositVault`. -/
def depositPricing (vData : Ptr) (amount total nav : UInt64) : SolanaM (UInt64 × UInt64) :=
  if total == 0 then do
    let minDep ← loadU64 vData PvOff.minDeposit
    SolanaM.require (amount >= minDep && amount > DEAD_PV_SHARES) PErr.invalidParams
    let next ← checkedAdd64 nav amount
    pure (amount - DEAD_PV_SHARES, next)
  else do
    SolanaM.require (nav > 0) PErr.nonzeroState
    let minted ← Math.mulDiv64 amount total nav
    SolanaM.require (minted > 0) PErr.invalidParams
    let next ← checkedAdd64 total minted
    pure (minted, next)

/-- Successful pricing exposes exact natural-number equations without wraparound. -/
theorem deposit_pricing_spec {vData : Ptr} {amount total nav minted newTotal : UInt64} {s t : SvmState}
    (room : MathSpecs.StackRoom s 8)
    (run : depositPricing vData amount total nav s = .ok (minted, newTotal) t) :
    MathSpecs.StackStep s t 8 ∧ SymExec.SymFrame (fun _ => False) s t ∧
      t.cpiHandler = s.cpiHandler ∧
      ((total.toNat = 0 ∧ DEAD_PV_SHARES.toNat < amount.toNat ∧
          minted.toNat = amount.toNat - DEAD_PV_SHARES.toNat ∧
          newTotal.toNat = nav.toNat + amount.toNat) ∨
        (0 < total.toNat ∧ 0 < nav.toNat ∧
          minted.toNat = amount.toNat * total.toNat / nav.toNat ∧
          newTotal.toNat = total.toNat + minted.toNat)) := by
  unfold depositPricing at run
  svm_symexec +split run
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hret
    subst t
    have positive := UInt64.lt_iff_toNat_lt.mp hreq.2
    exact ⟨.refl _ _, .refl _ _, rfl, Or.inl ⟨congrArg UInt64.toNat hc, positive,
      u64_sub_toNat_noWrap (Nat.le_of_lt positive), u64_add_toNat_noWrap hadd⟩⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hret
    have spec := MathSpecs.mulDiv64_full_spec _ _ _ _ _ _ room hmulDiv
    exact ⟨spec.2.2.2.2.1, SymExec.SymFrame.of_mulDiv64 room.1 hmulDiv,
      (MathSpecs.mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).2.2.2.2.2.2.2,
      Or.inr ⟨Nat.pos_of_ne_zero (fun zero => hc (UInt64.toNat_inj.mp zero)),
        UInt64.lt_iff_toNat_lt.mp hreq, spec.2.1, u64_add_toNat_noWrap hadd⟩⟩

/-- Successful opcode 2 dispatch reaches the deposit handler with the same entry state. -/
theorem vault_dispatch_deposit_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 2) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleDepositVault input s = .ok () t := by
  unfold PercolatorVault.dispatch at run
  obtain ⟨v, u, head, tail⟩ := (bind_ok_iff ..).mp run
  rw [parsed] at head
  cases head
  svm_symexec tail
  simpa [u64_add_0, opcode] using tail

/-- All failed opcode 2 handlers roll back every account, including receipt initialization and CPI. -/
theorem vault_compiled_deposit_revert {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {error : UInt64} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 2)
    (handler : handleDepositVault ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post) :
    executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi = c := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases dispatched : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err code state => rfl
  | ok result state =>
    cases result
    have selected := vault_dispatch_deposit_run parsed read dispatched
    rw [handler] at selected
    cases selected

/-- Exact unsigned seven-account Core collateral-deposit wire. -/
theorem deposit_cpi_decode {s t : SvmState}
    {program dex pfl owner token mint dexVault tokenProgram : AccountView} {accs amount : UInt64}
    (room : MathSpecs.StackRoom s 1208) (nz : (1208 : UInt64) < s.stackSp)
    (mems : ∀ a ∈ [dex, pfl, owner, token, mint, dexVault, tokenProgram], inAccMem a 88)
    (table : s.readU64 (accs + 0) = dex ∧ s.readU64 (accs + 8) = pfl ∧
      s.readU64 (accs + 16) = owner ∧ s.readU64 (accs + 24) = token ∧
      s.readU64 (accs + 32) = mint ∧ s.readU64 (accs + 40) = dexVault ∧
      s.readU64 (accs + 48) = tokenProgram)
    (run : cpiVaultTransfer7 program accs IxOp.depositCollateral amount 0 0 0 0 0 s = .ok () t) :
    let buf := s.stackSp - 1208
    let entries := Percolator.Verify.AbstractVaultWithdrawCpi.vtEntries dex pfl owner token mint dexVault tokenProgram
    let views := [dex, pfl, owner, token, mint, dexVault, tokenProgram]
    let L : CpiBufLayout := ⟨buf, buf + 40, buf + 280, entries, views, 0, 0⟩
    ∃ u, CpiInvokeSpec s u L.call program ⟨buf + 1120, 9⟩ entries views ∧
      SignedCpiCallSpec L.call u t ∧ CpiScratchFrame buf s.stackSp s u ∧
      CpiStaging.CfgKept s u ∧ u.mem (L.call.inv u).dataPtr = IxOp.depositCollateral ∧
      AccountFrameAuto.StepFrame (writableByte L.call u) s.stackSp.toNat s t := by
  intro buf entries views L
  have bg : CpiScratchBudget s 1208 buf := CpiScratchBudget.of_room room nz
  have fits := Percolator.Verify.AbstractVaultWithdrawCpi.vt_fits bg dex pfl owner token mint dexVault tokenProgram
  have fit : L.Fits buf s.stackSp := ⟨fits.ixBounds, fits.metasBounds, fits.infosBounds, fits.stackLimit,
    fits.disjIxMetas, fits.disjIxInfos, fits.disjMetasInfos, fits.metasCount, fits.viewsCount⟩
  obtain ⟨_, _, _, u, hOp, hM, hI, hX, wire, scratch, cfg, _, _, _, bytes, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 280) (kd := 1120) program IxOp.depositCollateral
      amount bg fit mems rfl rfl rfl (by decide)
      (by
        change 40 + 16 * 7 ≤ 1120
        decide)
      (by
        change 280 + 56 * 7 ≤ 1120
        decide)
      (by decide)
  unfold cpiVaultTransfer7 at run
  have hreq : ∀ (f : Unit → SolanaM Unit) (e : UInt64) (w : SvmState),
      (SolanaM.require ((0 : UInt64) ≤ MAX_LEGS) e >>= f) w = f () w := fun _ _ _ => rfl
  rw [hreq] at run
  iterate 7 rw [Percolator.Verify.AbstractVaultWithdrawCpi.bind_loadU64_eq] at run
  rw [table.1, table.2.1, table.2.2.1, table.2.2.2.1, table.2.2.2.2.1,
    table.2.2.2.2.2.1, table.2.2.2.2.2.2] at run
  simp only [show ¬ ((0 : UInt64) > 0) from by decide,
    show (7 : UInt64) + 0 = 7 from rfl, show ((0 : UInt8) != 0) = false from rfl, Bool.false_eq_true,
    ↓reduceIte] at run
  obtain ⟨_, _, allocRun, tail⟩ := (bind_ok_iff ..).mp run
  rw [show stackAlloc 1208 s = .ok buf { s with stackSp := buf } from rfl] at allocRun
  cases allocRun
  have grouped : (do
      (storeU8 (buf + 1120) 0 IxOp.depositCollateral >>= fun _ => storeU64 (buf + 1120) 1 amount)
      writeMetasList L.metasPtr L.entries
      writeInfosList L.infosPtr L.views
      CPI.writeInstruction buf program.keyPtr L.metasPtr (UInt64.ofNat L.entries.length) (buf + 1120) 9
      let rc ← sysInvokeSignedC buf (buf + 280) 7 0 0
      SolanaM.require (rc == 0) rc) { s with stackSp := buf } = .ok () t := by
    simpa only [L, entries, views, Percolator.Verify.AbstractVaultWithdrawCpi.vtEntries, writeMetasList,
      writeInfosList, bind_assoc, pure_bind, u64_add_assoc, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat, UInt64.reduceAdd] using tail
  obtain ⟨_, _, before, grouped⟩ := (bind_ok_iff ..).mp grouped
  rw [hOp] at before
  cases before
  obtain ⟨_, _, before, grouped⟩ := (bind_ok_iff ..).mp grouped
  rw [hM] at before
  cases before
  obtain ⟨_, _, before, grouped⟩ := (bind_ok_iff ..).mp grouped
  rw [hI] at before
  cases before
  obtain ⟨_, _, before, checked⟩ := (bind_ok_iff ..).mp grouped
  rw [hX] at before
  cases before
  have signed : SignedCpiCallSpec L.call u t := signedCall_of_checked (err := id) checked
  have payload := wire.bytes_of_ready_len (n := 9) bytes (by simp [u64ToLeBytes])
  change u.mem (L.call.inv u).dataPtr :: _ = IxOp.depositCollateral :: _ at payload
  have low : buf.toNat ≤ s.stackSp.toNat := bg.bNat.symm ▸ Nat.sub_le s.stackSp.toNat 1208
  exact ⟨u, wire, signed, scratch, cfg, (List.cons.inj payload).1,
    ⟨fun x out => (signed.frame.mem x fun h => out (h.imp
      (fun h => Nat.lt_of_lt_of_le (scratch.sp ▸ h) low) id)).trans
        (wire.above x (Nat.le_of_not_gt fun h => out (.inl h))),
      ⟨by omega, Nat.le_trans signed.frame.stack.2 (scratch.sp ▸ low)⟩,
      signed.frame.slotEq.trans scratch.slot⟩⟩

private theorem not_receipt_of_vault_size {progId bound : Pubkey} {c : Chain} {target : Pubkey}
    (hSize : PvOff.size.toNat ≤ (c.acctOrEmpty target).data.size) :
    ¬ VaultRecBound progId bound c target := by
  rintro ⟨a, lookup, _, size, _, _⟩
  rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup, size] at hSize
  exact (by decide : ¬ PvOff.size.toNat ≤ vaultReceiptLayout.size) hSize

private theorem vault_rec_bound_unique {progId b1 b2 : Pubkey} {c : Chain} {rec : Pubkey}
    (h1 : VaultRecBound progId b1 c rec) (h2 : VaultRecBound progId b2 c rec) : b1 = b2 := by
  obtain ⟨a, l1, _, _, _, r1⟩ := h1
  obtain ⟨b, l2, _, _, _, r2⟩ := h2
  have eq := Option.some.inj (l1.symm.trans l2)
  subst b
  exact r1.symm.trans r2

private theorem fresh_ite_eq {α : Type} {p q : Prop} [Decidable p] [Decidable q]
    (h : p ↔ ¬ q) (a b : α) : (if p then a else b) = (if q then b else a) := by
  by_cases hq : q
  · rw [ite_eq_right (fun hp => h.mp hp hq), ite_eq_left hq]
  · rw [ite_eq_left (h.mpr hq), ite_eq_right hq]

theorem vault_deposit_ledger_cases {progId pool target rec : Pubkey} {c c' : Chain}
    {keys : List Pubkey} {dead minted nav amount : Nat}
    (inv : VaultShareLedgerInv progId pool keys dead c)
    (oldPoolSize : PvOff.size.toNat ≤ (c.acctOrEmpty target).data.size)
    (poolSize : PvOff.size.toNat ≤ (c'.acctOrEmpty target).data.size)
    (live : target = pool → isLiveVault progId c' target)
    (receiptSize : (c.acctOrEmpty rec).data.size = PvRecOff.size.toNat)
    (oldReceipt : byteArrayReadU32 (c.acctOrEmpty rec).data 0 = 0 ∨ VaultRecBound progId target c rec)
    (created : VaultRecBound progId target c' rec)
    (identity : ∀ k, k ≠ target → k ≠ rec →
      (VaultRecBound progId pool c' k ↔ VaultRecBound progId pool c k))
    (owned : ∀ k a, k ≠ target → k ≠ rec → c.accts k = some a → a.owner = progId →
      ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (changed : vaultSharesOf c' rec =
      (if byteArrayReadU32 (c.acctOrEmpty rec).data 0 = 0 then 0 else vaultSharesOf c rec) + minted)
    (pending : vaultPendingOf c' rec =
      if byteArrayReadU32 (c.acctOrEmpty rec).data 0 = 0 then 0 else vaultPendingOf c rec)
    (pendingTotal : vaultTotalPendingShares c' target = vaultTotalPendingShares c target)
    (pricing : (vaultTotalShares c target = 0 ∧ DEAD_PV_SHARES.toNat < amount ∧
        minted = amount - DEAD_PV_SHARES.toNat ∧ vaultTotalShares c' target = nav + amount) ∨
      (0 < vaultTotalShares c target ∧
        vaultTotalShares c' target = vaultTotalShares c target + minted)) :
    ∃ keys' dead', VaultShareLedgerInv progId pool keys' dead' c' ∧ (dead = 0 ∨ dead' = dead) ∧
      vaultPendingSum c' keys' = vaultPendingSum c keys ∧
      dead' = if target = pool then
        deadAfterDeposit DEAD_PV_SHARES.toNat (vaultTotalShares c pool) nav dead else dead := by
  have oldNotRec : ∀ {b}, ¬ VaultRecBound progId b c target := not_receipt_of_vault_size oldPoolSize
  have newNotRec : ∀ {b}, ¬ VaultRecBound progId b c' target := not_receipt_of_vault_size poolSize
  have oldBind {b} (r : VaultRecBound progId b c rec) : b = target := by
    rcases oldReceipt with zero | valid
    · obtain ⟨a, old, _, _, magic, _⟩ := r
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup old, magic] at zero
      exact False.elim ((by decide : MAGIC_PVREC ≠ 0) zero)
    · exact vault_rec_bound_unique r valid
  have dataSame {k : Pubkey} (notTarget : k ≠ target) (notRec : k ≠ rec)
      {a} (old : c.accts k = some a) (owner : a.owner = progId) :
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    obtain ⟨a', post, _, data⟩ := owned k a notTarget notRec old owner
    rwa [AgaveAuto.acctOrEmpty_eq_of_lookup old, AgaveAuto.acctOrEmpty_eq_of_lookup post]
  have receiptData {k : Pubkey} (member : k ∈ keys) (notRec : k ≠ rec) :
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    have r := inv.receipts.sound k member
    have ⟨a, old, owner, _⟩ := r
    exact dataSame (fun eq => oldNotRec (eq ▸ r)) notRec old owner
  have shares (k : Pubkey) (member : k ∈ keys) (notRec : k ≠ rec) :=
    congrArg (fun d => (byteArrayReadU64 d PvRecOff.shares.toNat).toNat) (receiptData member notRec)
  have queues (k : Pubkey) (member : k ∈ keys) (notRec : k ≠ rec) :=
    congrArg (fun d => (byteArrayReadU64 d PvRecOff.pendingWithdrawShares.toNat).toNat)
      (receiptData member notRec)
  have receipts (k : Pubkey) (notRec : k ≠ rec) :
      VaultRecBound progId pool c' k ↔ VaultRecBound progId pool c k := by
    by_cases eq : k = target
    · exact eq ▸ iff_of_false newNotRec oldNotRec
    · exact identity k eq notRec
  by_cases tracked : target = pool
  · subst target
    have fresh : byteArrayReadU32 (c.acctOrEmpty rec).data 0 = 0 ↔ rec ∉ keys := by
      constructor
      · intro zero member
        obtain ⟨a, old, _, _, magic, _⟩ := inv.receipts.sound rec member
        rw [AgaveAuto.acctOrEmpty_eq_of_lookup old, magic] at zero
        exact (by decide : MAGIC_PVREC ≠ 0) zero
      · exact fun absent => oldReceipt.resolve_right (fun r => absent (inv.receipts.complete rec r))
    have prior := fresh_ite_eq fresh 0 (vaultSharesOf c rec)
    have queue := fresh_ite_eq fresh 0 (vaultPendingOf c rec)
    obtain ⟨dead', ledger, fixed, exactDead⟩ := vault_deposit_ledger inv (live rfl) created receipts
      (changed.trans (congrArg (· + minted) prior)) shares (pending.trans queue) queues pendingTotal pricing
    exact ⟨depositKeys rec keys, dead', ledger, fixed,
      deposit_pending_sum inv.receipts.nodup (pending.trans queue) queues,
      by simpa only [ite_true] using exactDead⟩
  · have notRec : pool ≠ rec := by
      intro eq
      obtain ⟨a, old, _, size, _⟩ := inv.vaultLive
      rw [← eq, AgaveAuto.acctOrEmpty_eq_of_lookup old] at receiptSize
      have hne : a.data.size ≠ 152 := size ▸ by decide
      exact hne receiptSize
    obtain ⟨a, old, owner, size, magic⟩ := inv.vaultLive
    obtain ⟨a', post, ownerEq, dataEq⟩ := owned pool a (Ne.symm tracked) notRec old owner
    have poolData := dataSame (Ne.symm tracked) notRec old owner
    have allReceipts (k : Pubkey) : VaultRecBound progId pool c' k ↔ VaultRecBound progId pool c k := by
      by_cases eq : k = rec
      · exact eq ▸ iff_of_false (fun r => tracked (vault_rec_bound_unique r created).symm)
          (fun r => tracked (oldBind r).symm)
      · exact receipts k eq
    have listedNotRec (k : Pubkey) (member : k ∈ keys) : k ≠ rec := fun eq =>
      tracked (oldBind (inv.receipts.sound rec (eq ▸ member))).symm
    refine ⟨keys, dead, vault_ledger_of_fields allReceipts
      ⟨a', post, ownerEq.trans owner, dataEq ▸ size, dataEq ▸ magic⟩
      (congrArg (fun d => (byteArrayReadU64 d PvOff.totalShares.toNat).toNat) poolData)
      (congrArg (fun d => (byteArrayReadU64 d PvOff.totalPendingShares.toNat).toNat) poolData)
      (fun k member => shares k member (listedNotRec k member))
      (fun k member => queues k member (listedNotRec k member)) inv, Or.inr rfl,
      sumMap_congr (fun k member => queues k member (listedNotRec k member)), by simp only [tracked, ite_false]⟩

structure DepositAccounts where
  n : UInt64
  vault : AccountView
  receipt : AccountView
  depositor : AccountView
  depositorTok : AccountView
  dex : AccountView
  vaultPfl : AccountView
  mint : AccountView
  dexVault : AccountView
  tokProg : AccountView
  percProg : AccountView
  ix : LeanSVM.ByteSlice
  progId : Ptr

/-- The handler suffix after the pure admission checks, before receipt initialization. -/
def depositBody (a : DepositAccounts) (amount : UInt64) (rMagic : UInt32) : SolanaM Unit := do
  let vData := a.vault.dataPtr
  let rData := a.receipt.dataPtr
  if rMagic == 0 then
    SolanaM.require (← AccountView.isSigner a.receipt) Err.missingRequiredSignature
    CPI.zeroWords rData 0 (PvRecOff.size >>> 3)
    storeU32 rData PvRecOff.magic MAGIC_PVREC
    pubkeyCopy (rData + PvRecOff.vault) (AccountView.keyPtr a.vault)
    pubkeyCopy (rData + PvRecOff.owner) (AccountView.keyPtr a.depositor)
  else
    SolanaM.require (rMagic == MAGIC_PVREC) PErr.invalidMagic
    SolanaM.require (← pubkeyEq (rData + PvRecOff.vault) (AccountView.keyPtr a.vault)) VErr.vaultMismatch
    SolanaM.require (← pubkeyEq (rData + PvRecOff.owner) (AccountView.keyPtr a.depositor)) PErr.ownerMismatch

  let minSharesOut ← OracleAmmMatcher.ammOptIxU64 a.ix 17 9
  let curSlot ← PercolatorVault.getClockSlot
  let nMkts ← pvDepositMktCount vData a.vaultPfl a.n
  let mktStart ← if nMkts > 0 then AccountView.nextCursor a.percProg else pure 0
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0  mktStart
  storeU64 mCtx 8  (AccountView.keyPtr a.percProg)
  storeU64 mCtx 16 nMkts
  let (totCap, navDep) ← loadFreshPvNav vData a.vaultPfl a.percProg mCtx curSlot 1
  pvCheckDepositSpotAligned vData a.vaultPfl a.percProg mCtx
  SolanaM.require (navDep == totCap) PErr.nonzeroState
  let depCap ← loadU64 vData PvOff.depositCap
  let postNav ← checkedAdd64 navDep amount
  if depCap > 0 then SolanaM.require (postNav <= depCap) VErr.capExceeded

  let totSh ← loadU64 vData PvOff.totalShares
  let (mintSh, newTotSh) ← if totSh == 0 then do
      let minDep ← loadU64 vData PvOff.minDeposit
      SolanaM.require (amount >= minDep && amount > DEAD_PV_SHARES) PErr.invalidParams
      let tot ← checkedAdd64 navDep amount
      pure (amount - DEAD_PV_SHARES, tot)
    else do
      SolanaM.require (navDep > 0) PErr.nonzeroState
      let m ← Math.mulDiv64 amount totSh navDep
      SolanaM.require (m > 0) PErr.invalidParams
      let tot ← checkedAdd64 totSh m
      pure (m, tot)

  SolanaM.require (mintSh >= minSharesOut) VErr.minSharesNotMet

  pvApplyDepositReceipt rData vData (rMagic != 0) curSlot amount mintSh newTotSh

  let accs7 ← stackAlloc 56
  storeU64 accs7 0  a.dex
  storeU64 accs7 8  a.vaultPfl
  storeU64 accs7 16 a.depositor
  storeU64 accs7 24 a.depositorTok
  storeU64 accs7 32 a.mint
  storeU64 accs7 40 a.dexVault
  storeU64 accs7 48 a.tokProg
  cpiVaultTransfer7 a.percProg accs7 IxOp.depositCollateral amount 0 0 0

/-- Pure admission facts are all obtained before the first receipt write. -/
structure DepositAdmission (a : DepositAccounts) (input : Ptr) (s : SvmState) : Prop where
  parsed : Input.parseIxOnly input s = .ok (a.n, a.vault, a.ix, a.progId) s
  count : 10 ≤ a.n.toNat
  next0 : AccountView.nextCursor a.vault s = .ok a.receipt s
  next1 : AccountView.nextCursor a.receipt s = .ok a.depositor s
  next2 : AccountView.nextCursor a.depositor s = .ok a.depositorTok s
  next3 : AccountView.nextCursor a.depositorTok s = .ok a.dex s
  next4 : AccountView.nextCursor a.dex s = .ok a.vaultPfl s
  next5 : AccountView.nextCursor a.vaultPfl s = .ok a.mint s
  next6 : AccountView.nextCursor a.mint s = .ok a.dexVault s
  next7 : AccountView.nextCursor a.dexVault s = .ok a.tokProg s
  next8 : AccountView.nextCursor a.tokProg s = .ok a.percProg s
  canonical : ∀ v ∈ [a.vault, a.receipt, a.depositor, a.depositorTok, a.dex,
    a.vaultPfl, a.mint, a.dexVault, a.tokProg, a.percProg], s.readU8 v = ABI.nonDupMarker
  wp : s.readU8 (a.vault + ABI.accIsWritableOffset) ≠ 0
  wr : s.readU8 (a.receipt + ABI.accIsWritableOffset) ≠ 0
  poolOwned : accOwner s a.vault = readPubkey s a.progId
  poolLength : s.readU64 (a.vault + ABI.accDataLenOffset) = PvOff.size
  poolMagic : s.readU32 (a.vault.dataPtr + PvOff.magic) = MAGIC_PVAULT
  recOwned : accOwner s a.receipt = readPubkey s a.progId
  recLength : s.readU64 (a.receipt + ABI.accDataLenOffset) = PvRecOff.size

/-- Decoding the compiled handler reaches the actual initialization and pricing suffix. -/
theorem deposit_handler_split {input : Ptr} {s t : SvmState}
    (run : handleDepositVault input s = .ok () t) :
    ∃ a, DepositAdmission a input s ∧
      depositBody a (s.readU64 (a.ix.ptr + 1)) (s.readU32 (a.receipt.dataPtr + PvRecOff.magic)) s = .ok () t := by
  unfold handleDepositVault at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg]
  refine ⟨⟨n, vault, receipt, depositor, depositorTok, dex, vaultPfl, mint, dexVault, tokProg, percProg,
    ix, progId⟩, ?_, ?_⟩
  · refine ⟨hparse, ?_, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4,
      hcursor_5, hcursor_6, hcursor_7, hcursor_8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact UInt64.le_iff_toNat_le.mp hreq.1
    · intro v member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals assumption
    all_goals assumption
  · exact run

private theorem deposit_parse_feed_pure (feed : AccountView) (a b c : Ptr) (ft : UInt8)
    (p q : Bool) (m cs ct : UInt64) :
    PureM (OracleAdapter.parseOracleFeed feed a b c ft p q m cs ct) := by
  haveI : ∀ a b, SvmPeel.PureOp (OracleAdapter.scaleU64ToE6 a b) := fun _ _ => ⟨by
    unfold OracleAdapter.scaleU64ToE6
    exact SvmPeel.PureOp.pureM⟩
  haveI : ∀ a b, SvmPeel.PureOp (OracleAdapter.scaleU64ToE6Ceil a b) := fun _ _ => ⟨by
    unfold OracleAdapter.scaleU64ToE6Ceil
    exact SvmPeel.PureOp.pureM⟩
  haveI : ∀ a b c, SvmPeel.PureOp (OracleAdapter.divU128By64 a b c) := fun _ _ _ => ⟨by
    unfold OracleAdapter.divU128By64
    exact SvmPeel.PureOp.pureM⟩
  haveI : ∀ a b c, SvmPeel.PureOp (OracleAdapter.divU128By64Ceil a b c) := fun _ _ _ => ⟨by
    unfold OracleAdapter.divU128By64Ceil
    exact SvmPeel.PureOp.pureM⟩
  haveI : ∀ a b c, SvmPeel.PureOp (OracleAdapter.scaleU128ToE6 a b c) := fun _ _ _ => ⟨by
    unfold OracleAdapter.scaleU128ToE6
    exact SvmPeel.PureOp.pureM⟩
  unfold OracleAdapter.parseOracleFeed
  dsimp only
  repeat'
    first
    | exact SvmPeel.PureOp.pureM
    | refine PureM.bind SvmPeel.PureOp.pureM fun _ => ?_
    | refine PureM.ite _ (fun _ => ?_) fun _ => ?_

def DepositCfg (s t : SvmState) : Prop :=
  t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs

private theorem deposit_mul_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {a b d : UInt64} {s t : SvmState}
    (run : (Math.mulDiv64 a b d >>= f) s = .ok r t) :
    ∃ q u, Math.mulDiv64 a b d s = .ok q u ∧ DepositCfg s u ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨q, u, head, (LinkedCpiAuto.SwapCpiFree.mulDiv64 a b d).preserves_cfg head, tail⟩

/-- One live market/feed validation uses only arithmetic scratch on the stack. -/
theorem deposit_pair_stack {vData ammData : Ptr} {perc market feed : AccountView}
    {slot ts : UInt64} {s t : SvmState} {isWithdraw : Bool}
    (room : 8 ≤ s.stackSp.toNat) (_hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvDepositPairAligned vData ammData perc market feed slot ts isWithdraw s = .ok () t) :
    SymExec.SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 8 := by
  haveI : ∀ d mid i n, SvmPeel.PureOp (OracleAmmMatcher.findAmmMarketSlotLoop d mid i n) :=
    fun d mid i n => ⟨Percolator.Verify.TypedOracleAmmSpecs.pure_findAmmMarketSlotLoop d mid i n⟩
  haveI : ∀ feed a b c ft p q m cs ct,
      SvmPeel.PureOp (OracleAdapter.parseOracleFeed feed a b c ft p q m cs ct) :=
    fun feed a b c ft p q m cs ct => ⟨deposit_parse_feed_pure feed a b c ft p q m cs ct⟩
  unfold pvDepositPairAligned at run
  svm_symexec +split run using [PercolatorVault.requireNonDup]
  all_goals
    first
    | exact ⟨hframe, hstack⟩
    | subst t
      exact ⟨.refl _ _, .refl _ _⟩

private theorem deposit_pair_step {β : Type} {f : Unit → SolanaM β} {r : β}
    {vData ammData : Ptr} {perc market feed : AccountView} {slot ts : UInt64} {s t : SvmState} {isWithdraw : Bool}
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (pvDepositPairAligned vData ammData perc market feed slot ts isWithdraw >>= f) s = .ok r t) :
    ∃ u, pvDepositPairAligned vData ammData perc market feed slot ts isWithdraw s = .ok () u ∧
      SymExec.SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u 8 ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have effect := deposit_pair_stack room hi head
  exact ⟨u, head, effect.1, effect.2, tail⟩

/-- Every market/feed pair frames all account memory, including vault and receipt queues. -/
theorem deposit_pairs_stack {vData ammData : Ptr} {perc : AccountView}
    {mc fc rem slot ts : UInt64} {s t : SvmState} {isWithdraw : Bool}
    (room : rem.toNat * 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvDepositPairsLoop vData ammData perc mc fc rem slot ts isWithdraw s = .ok () t) :
    SymExec.SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t (rem.toNat * 8) := by
  by_cases active : rem > 0
  · have pos : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp active
    have next : (rem - 1).toNat = rem.toNat - 1 := u64_sub_toNat_noWrap (by
      change 1 ≤ rem.toNat
      exact pos)
    unfold pvDepositPairsLoop at run
    simp only [active, ↓reduceDIte] at run
    svm_symexec run using [deposit_pair_step]
    have tail := deposit_pairs_stack (s := s₁) (by
        rw [next]
        have := hstack.1
        omega) (Nat.le_trans hstack.2 hi) run
    have lo := tail.2.1
    rw [next] at lo
    exact ⟨hframe.trans_same tail.1, by
      have := hstack.1
      have := hstack.2
      omega, Nat.le_trans tail.2.2 hstack.2⟩
  · unfold pvDepositPairsLoop at run
    simp only [active, ↓reduceDIte, pure_ok_iff] at run
    rcases run with ⟨_, rfl⟩
    exact ⟨.refl _ _, .refl _ _⟩
termination_by rem.toNat
decreasing_by omega

theorem deposit_initialize_frame {a : DepositAccounts} {priced initialized : SvmState}
    (poolSpan : SpanValid a.vault.dataPtr PvOff.size)
    (receiptSpan : SpanValid a.receipt.dataPtr PvRecOff.size)
    (separate : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size)
    (poolKey : SpanValid a.vault.keyPtr 32)
    (_ownerKey : SpanValid a.depositor.keyPtr 32)
    (poolKeySeparate : spansDisjoint a.receipt.dataPtr PvRecOff.size a.vault.keyPtr 32)
    (ownerKeySeparate : spansDisjoint a.receipt.dataPtr PvRecOff.size a.depositor.keyPtr 32)
    (run : (if priced.readU32 (a.receipt.dataPtr + PvRecOff.magic) == 0 then do
          SolanaM.require (← AccountView.isSigner a.receipt) Err.missingRequiredSignature
          CPI.zeroWords a.receipt.dataPtr 0 (PvRecOff.size >>> 3)
          storeU32 a.receipt.dataPtr PvRecOff.magic MAGIC_PVREC
          pubkeyCopy (a.receipt.dataPtr + PvRecOff.vault) a.vault.keyPtr
          pubkeyCopy (a.receipt.dataPtr + PvRecOff.owner) a.depositor.keyPtr
        else do
          SolanaM.require (priced.readU32 (a.receipt.dataPtr + PvRecOff.magic) == MAGIC_PVREC)
            PErr.invalidMagic
          SolanaM.require (← pubkeyEq (a.receipt.dataPtr + PvRecOff.vault) a.vault.keyPtr) VErr.vaultMismatch
          SolanaM.require (← pubkeyEq (a.receipt.dataPtr + PvRecOff.owner) a.depositor.keyPtr) PErr.ownerMismatch)
          priced = .ok () initialized) :
    MemStackOr priced initialized (inSpan a.receipt.dataPtr PvRecOff.size) ∧
      initialized.stackSp = priced.stackSp ∧
      initialized.readU64 (a.receipt.dataPtr + PvRecOff.shares) =
        (if priced.readU32 (a.receipt.dataPtr + PvRecOff.magic) == 0 then 0
          else priced.readU64 (a.receipt.dataPtr + PvRecOff.shares)) ∧
      initialized.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
        (if priced.readU32 (a.receipt.dataPtr + PvRecOff.magic) == 0 then 0
          else priced.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)) ∧
      initialized.readU32 (a.receipt.dataPtr + PvRecOff.magic) = MAGIC_PVREC ∧
      readPubkey initialized (a.receipt.dataPtr + PvRecOff.vault) = accKey priced a.vault ∧
      initialized.cpiHandler = priced.cpiHandler := by
  split at run
  · rename_i fresh
    svm_symexec run
    have zero := zeroWords_span receiptSpan (by decide) (by assumption)
    have zeroHandler := zeroWords_cpiPres a.receipt.dataPtr 0 (PvRecOff.size >>> 3)
      priced () _ (by assumption)
    refine ⟨by svm_pres_close, by svm_pres_close, ?_, ?_, by svm_pres_close, by svm_pres_close,
      Eq.trans (by svm_pres_close) zeroHandler⟩
    · simp only [fresh, ite_true]
      rw [← readU64_zero_of_span receiptSpan (off := PvRecOff.shares) (by decide) zero.1]
      svm_pres_close
    · simp only [fresh, ite_true]
      rw [← readU64_zero_of_span receiptSpan (off := PvRecOff.pendingWithdrawShares) (by decide) zero.1]
      svm_pres_close
  · rename_i old
    svm_symexec run
    subst initialized
    exact ⟨MemStackOr.refl _ _, rfl, by simp [old], by simp [old], hreq, hreq_1, rfl⟩

private theorem deposit_skip_pure (cur rem : UInt64) : PureM (pvSkipAccounts cur rem) := by
  intro s r t run
  induction cur, rem using pvSkipAccounts.induct generalizing s r t with
  | case1 cur rem hp ih =>
    rw [pvSkipAccounts] at run
    svm_symexec run
    exact ih nxt s r t run
  | case2 cur rem hp =>
    rw [pvSkipAccounts] at run
    svm_symexec run
    exact hpost

/-- The open-vault spot gate frames all account bytes, for the serialized account-count bound. -/
theorem deposit_spot_stack {vData mCtx : Ptr} {pfl perc : AccountView} {s t : SvmState} {isWithdraw : Bool}
    (room : 2080 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (count : (s.readU64 (mCtx + 16)).toNat ≤ 255)
    (run : pvCheckDepositSpotAligned vData pfl perc mCtx isWithdraw s = .ok () t) :
    SymExec.SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 2080 := by
  haveI : ∀ cur rem, SvmPeel.PureOp (pvSkipAccounts cur rem) := fun cur rem => ⟨deposit_skip_pure cur rem⟩
  unfold pvCheckDepositSpotAligned at run
  svm_symexec +split run using [PercolatorVault.requireNonDup, OracleAdapter.getClockSlotAndTs]
  · have effect := deposit_pairs_stack (s := s₂) (rem := s.readU64 (mCtx + 16))
      (by
        have := hstack.1
        omega) (Nat.le_trans hstack.2 hi) run
    have pairFrame := effect.1
    have lo := effect.2.1
    exact ⟨by svm_pres_close, by
      have := hstack.1
      omega, Nat.le_trans effect.2.2 hstack.2⟩
  · subst t
    exact ⟨.refl _ _, .refl _ _⟩

/-- Atomic rollback preserves the complete ledger and exact aggregate pending shares. -/
theorem vault_compiled_deposit_reverted_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {error : UInt64} {post : SvmState} {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 2)
    (handler : handleDepositVault ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) ∧
      vaultTotalPendingShares
        (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) vault =
        vaultTotalPendingShares c vault := by
  rw [vault_compiled_deposit_revert bounds nonempty opcode handler]
  exact ⟨inv, rfl⟩

/-- Exact pending sums and the two ledger equations force the stored aggregate to stay unchanged. -/
theorem deposit_total_pending_exact {progId vault : Pubkey} {c post : Chain}
    {keys keys' : List Pubkey} {dead dead' : Nat}
    (inv : VaultShareLedgerInv progId vault keys dead c)
    (after : VaultShareLedgerInv progId vault keys' dead' post)
    (pendingSum : vaultPendingSum post keys' = vaultPendingSum c keys) :
    vaultTotalPendingShares post vault = vaultTotalPendingShares c vault := by
  rw [after.totalPendingShares_eq, pendingSum, inv.totalPendingShares_eq]

private structure DepositLayout (a : DepositAccounts) : Prop where
  poolSpan : SpanValid a.vault.dataPtr PvOff.size
  receiptSpan : SpanValid a.receipt.dataPtr PvRecOff.size
  separate : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size
  poolKey : SpanValid a.vault.keyPtr 32
  ownerKey : SpanValid a.depositor.keyPtr 32
  poolKeySeparate : spansDisjoint a.receipt.dataPtr PvRecOff.size a.vault.keyPtr 32
  ownerKeySeparate : spansDisjoint a.receipt.dataPtr PvRecOff.size a.depositor.keyPtr 32

private structure DepositSlots {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (a : DepositAccounts) : Prop where
  nd : ∀ i, b.nonDup i = true
  pool : a.vault = b.slotPtr 0
  receipt : a.receipt = b.slotPtr 1
  owner : a.depositor = b.slotPtr 2
  token : a.depositorTok = b.slotPtr 3
  dex : a.dex = b.slotPtr 4
  pfl : a.vaultPfl = b.slotPtr 5
  mint : a.mint = b.slotPtr 6
  vault : a.dexVault = b.slotPtr 7
  tokProg : a.tokProg = b.slotPtr 8
  core : a.percProg = b.slotPtr 9
  program : a.progId = b.progIdPtr

theorem deposit_bundle_layout {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (nd : ∀ i, b.nonDup i = true)
    {a : DepositAccounts} (pool : a.vault = b.slotPtr 0) (rec : a.receipt = b.slotPtr 1)
    (owner : a.depositor = b.slotPtr 2)
    (poolSize : PvOff.size.toNat ≤ (b.acct 0).data.size)
    (recSize : PvRecOff.size.toNat ≤ (b.acct 1).data.size) : DepositLayout a := by
  have p := FrameAuto.slot_data_span (b := b) (i := 0) (w := PvOff.size) (nd 0)
    (Nat.le_trans poolSize (Nat.le_add_right _ _))
  have r := FrameAuto.slot_data_span (b := b) (i := 1) (w := PvRecOff.size) (nd 1)
    (Nat.le_trans recSize (Nat.le_add_right _ _))
  have key (i : Fin 10) : FrameAuto.WithinSlot b i (AccountView.keyPtr (b.slotPtr i.val)) 32 :=
    FrameAuto.slot_subspan (off := ABI.accKeyOffset) (nd i)
      (by
          change 8 + 32 ≤ 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat
          omega)
  exact ⟨pool ▸ FrameAuto.slot_spanValid p (nd 0), rec ▸ FrameAuto.slot_spanValid r (nd 1),
    pool ▸ rec ▸ FrameAuto.slots_disjoint p r (by decide) (nd 0) (nd 1),
    pool ▸ FrameAuto.slot_spanValid (key 0) (nd 0), owner ▸ FrameAuto.slot_spanValid (key 2) (nd 2),
    rec ▸ pool ▸ FrameAuto.slots_disjoint r (key 0) (by decide) (nd 1) (nd 0),
    rec ▸ owner ▸ FrameAuto.slots_disjoint r (key 2) (by decide) (nd 1) (nd 2)⟩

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
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10)
    (poolCanonical : b.nonDup 0 = true) (receiptCanonical : b.nonDup 1 = true)
    (poolSize : PvOff.size.toNat ≤ (b.acct 0).data.size)
    (receiptSize : PvRecOff.size.toNat ≤ (b.acct 1).data.size) :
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
    (poolSize : PvOff.size.toNat ≤ (b.acct 0).data.size)
    (receiptSize : PvRecOff.size.toNat ≤ (b.acct 1).data.size)
    (pre : initial.mem = (serializeTx c metas signers ix progId).mem)
    (frame : MemStackOr initial written (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨
      inSpan (b.dataPtr 1) PvRecOff.size x)) :
    AgaveAuto.AccountFrame c (commitTx c metas signers written)
      (fun k => k = b.key 0 ∨ k = b.key 1) :=
  AgaveAuto.accountFrame_of_avoid b.hB pre frame
    (deposit_pre_slots_avoid b poolCanonical receiptCanonical poolSize receiptSize)

theorem deposit_cpi_commit_zero {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo}
    (nd : b.nonDup j = true)
    (header : AccMemUnchanged b.sPre s (b.slotPtr j.val) 88)
    (env : CpiAgaveStrict progId s.cpiHandler)
    (run : CpiStep call 0 s t)
    (reject : defaultCpiHandler s.mem (call.inv s) = (1, s.mem))
    (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (ownerPtr : info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val))
    (lamportsPtr : info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset)
    (dataPtr : info.dataPtr = b.dataPtr j.val)
    (dataLen : info.dataLen = UInt64.ofNat (b.acct j).data.size)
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

private theorem deposit_ceil_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {a b d : UInt64} {s t : SvmState}
    (run : (Math.mulDiv64Ceil a b d >>= f) s = .ok r t) :
    ∃ q u, Math.mulDiv64Ceil a b d s = .ok q u ∧ DepositCfg s u ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨q, u, head, (LinkedCpiAuto.SwapCpiFree.mulDiv64Ceil a b d).preserves_cfg head, tail⟩

private theorem deposit_margin_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {eff oi raw mark bps floor : UInt64} {s t : SvmState}
    (run : (pvComputeMarginWithAdlFloor eff oi raw mark bps floor >>= f) s = .ok r t) :
    ∃ q u, pvComputeMarginWithAdlFloor eff oi raw mark bps floor s = .ok q u ∧
      DepositCfg s u ∧ f q u = .ok r t := by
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
    ∃ u, verifyLegMarketEntryKLoop mkt lp perc slot rem mode s = .ok () u ∧
      DepositCfg s u ∧ f () u = .ok r t := by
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
    ∃ q u, scanPvPflPosPnlLoop data ctx slot idx acc mode s = .ok q u ∧
      DepositCfg s u ∧ f q u = .ok r t := by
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

private theorem deposit_pairs_config {vData ammData : Ptr} {perc : AccountView}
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

private def depositTable (a : DepositAccounts) : SolanaM Ptr := do
  let accs ← stackAlloc 56
  storeU64 accs 0 a.dex
  storeU64 accs 8 a.vaultPfl
  storeU64 accs 16 a.depositor
  storeU64 accs 24 a.depositorTok
  storeU64 accs 32 a.mint
  storeU64 accs 40 a.dexVault
  storeU64 accs 48 a.tokProg
  pure accs

private theorem deposit_bind_ite {α β : Type} (p : Prop) [Decidable p]
    (left right : SolanaM α) (f : α → SolanaM β) :
    ((if p then left else right) >>= f) = if p then left >>= f else right >>= f := by
  by_cases h : p
  · simp only [h, ite_true]
  · simp only [h, ite_false]

private theorem deposit_body_split {a : DepositAccounts} {amount : UInt64} {magic : UInt32}
    {s t : SvmState} (run : depositBody a amount magic s = .ok () t) :
    ∃ initialized preState priced written staged minOut slot nav minted total accs,
      depositInit a magic s = .ok () initialized ∧
      depositPrefix a amount initialized = .ok (minOut, slot, nav) preState ∧
      depositPricing a.vault.dataPtr amount (preState.readU64 (a.vault.dataPtr + PvOff.totalShares))
        nav preState = .ok (minted, total) priced ∧
      pvApplyDepositReceipt a.receipt.dataPtr a.vault.dataPtr (magic != 0) slot amount minted total
        priced = .ok () written ∧
      depositTable a written = .ok accs staged ∧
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

theorem deposit_clock_config {p rc : UInt64} {s t : SvmState}
    (run : sysGetClock p s = .ok rc t) : DepositCfg s t :=
  (SwapCpiFree.sysGetClock p).preserves_cfg run

theorem deposit_spot_config {vData ctx : Ptr} {isWithdraw : Bool} {pfl perc : AccountView} {s t : SvmState}
    (room : 40 ≤ s.stackSp.toNat)
    (run : pvCheckDepositSpotAligned vData pfl perc ctx isWithdraw s = .ok () t) : DepositCfg s t := by
  haveI : ∀ cur rem, SvmPeel.PureOp (pvSkipAccounts cur rem) := fun cur rem => ⟨deposit_skip_pure cur rem⟩
  unfold pvCheckDepositSpotAligned at run
  svm_symexec +split run using [PercolatorVault.requireNonDup, OracleAdapter.getClockSlotAndTs]
  all_goals try exact room
  · have tail := deposit_pairs_config run
    have clock := deposit_clock_config hclock
    simpa only [DepositCfg, hs₁, SymExec.withStackSp] using
      And.intro (tail.1.trans clock.1) (tail.2.trans clock.2)
  · subst t
    exact ⟨rfl, rfl⟩

private theorem deposit_nav_full_step {β : Type} {f : (UInt64 × UInt64) → SolanaM β} {r : β}
    {data ctx slot : UInt64} {pfl perc : AccountView} {s t : SvmState}
    (room : 192 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (ctxEq : ctx = s.stackSp)
    (run : (loadFreshPvNav data pfl perc ctx slot 1 >>= f) s = .ok r t) :
    ∃ q u, loadFreshPvNav data pfl perc ctx slot 1 s = .ok q u ∧
      SymExec.SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u 192 ∧
      DepositCfg s u ∧ u.readU64 (ctx + 16) = s.readU64 (ctx + 16) ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have effect := vault_nav_stack room hi head
  have limit : STACK_MEM_HI.toNat + 24 < 2 ^ 64 := by decide
  have nw : (s.stackSp + 16).toNat = s.stackSp.toNat + 16 := u64_add_toNat_noWrap (by
    change s.stackSp.toNat + 16 < 2 ^ 64
    omega)
  refine ⟨q, u, head, effect.1, effect.2, deposit_nav_config head,
    effect.1.readU64_preserved (by
      rw [ctxEq, nw]
      omega) (by
      rw [ctxEq, nw]
      change s.stackSp.toNat + 16 + 8 ≤ 2 ^ 64
      omega) (fun _ _ hit => hit), tail⟩

private theorem deposit_spot_full_step {β : Type} {f : Unit → SolanaM β} {r : β}
    {data ctx : UInt64} {pfl perc : AccountView} {s t : SvmState}
    (room : 2080 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (count : (s.readU64 (ctx + 16)).toNat ≤ 255)
    (run : (pvCheckDepositSpotAligned data pfl perc ctx false >>= f) s = .ok r t) :
    ∃ u, pvCheckDepositSpotAligned data pfl perc ctx false s = .ok () u ∧
      SymExec.SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u 2080 ∧
      DepositCfg s u ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have effect := deposit_spot_stack room hi count head
  exact ⟨u, head, effect.1, effect.2, deposit_spot_config (by omega) head, tail⟩

theorem deposit_count_bound {data : Ptr} {pfl : AccountView} {n count : UInt64} {s t : SvmState}
    (bound : n.toNat ≤ 255) (enough : 10 ≤ n.toNat)
    (run : pvDepositMktCount data pfl n s = .ok count t) : count.toNat ≤ 255 := by
  unfold pvDepositMktCount at run
  svm_symexec +split run
  · subst count
    rw [u64_sub_toNat_noWrap (by
      change 10 ≤ n.toNat
      exact enough)]
    change n.toNat - 10 ≤ 255
    omega
  · subst count
    have lower := UInt64.le_iff_toNat_le.mp hreq_2.1
    rw [UInt64.toNat_shiftRight, u64_sub_toNat_noWrap (by
      change 11 ≤ n.toNat
      change 13 ≤ n.toNat at lower
      omega)]
    change (n.toNat - 11) / 2 ≤ 255
    omega

private theorem deposit_count_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {data : Ptr} {pfl : AccountView} {n : UInt64} {s t : SvmState}
    (bound : n.toNat ≤ 255) (enough : 10 ≤ n.toNat)
    (run : (pvDepositMktCount data pfl n >>= f) s = .ok r t) :
    ∃ count, count.toNat ≤ 255 ∧ f count s = .ok r t := by
  obtain ⟨count, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have pureOp : PureM (pvDepositMktCount data pfl n) := by
    unfold pvDepositMktCount
    exact SvmPeel.PureOp.pureM
  exact ⟨count, deposit_count_bound bound enough head, (pureOp s count u head) ▸ tail⟩

private theorem deposit_prefix_spec {a : DepositAccounts} {amount minOut slot nav : UInt64}
    {s t : SvmState} (room : MathSpecs.StackRoom s 2400)
    (bound : a.n.toNat ≤ 255) (enough : 10 ≤ a.n.toNat)
    (run : depositPrefix a amount s = .ok (minOut, slot, nav) t) :
    SymExec.SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 2400 ∧ DepositCfg s t := by
  obtain ⟨lo, hi⟩ := room
  unfold depositPrefix at run
  obtain ⟨optional, u, head, run⟩ := (bind_ok_iff ..).mp run
  have pureOp : PureM (OracleAmmMatcher.ammOptIxU64 a.ix 17 9) := by
    unfold OracleAmmMatcher.ammOptIxU64
    exact SvmPeel.PureOp.pureM
  have same := pureOp s optional u head
  subst u
  unfold PercolatorVault.getClockSlot at run
  svm_symexec +split run using [deposit_count_step, deposit_nav_full_step, deposit_spot_full_step]
  all_goals try first | assumption | rfl | omega
  all_goals try (solve | simp_all only [writeU64_stackSp, SymExec.withStackSp])
  all_goals try (solve |
    rw [hloadFreshPvNav_2, show s₆.readU64 (ctx + 16) = count from by svm_pres_close]
    exact hpvDepositMktCount)
  all_goals
    refine ⟨by svm_pres_close, PeelFrameAuto.StackStep.mono hstack (by decide), ?_⟩
    have lw64 (w : SvmState) (p v : Ptr) : (w.writeU64 p v).linkedCalleeProgs = w.linkedCalleeProgs := rfl
    have startCfg : DepositCfg s s₆ := by
      simpa only [DepositCfg, hs₆, hs₅, hs₄, hs₃, hs₁, SymExec.withStackSp,
        writeU64_cpiHandler, lw64] using deposit_clock_config hclock
    exact ⟨hpvCheckDepositSpotAligned_1.1.trans (hloadFreshPvNav_1.1.trans startCfg.1),
      hpvCheckDepositSpotAligned_1.2.trans (hloadFreshPvNav_1.2.trans startCfg.2)⟩

private theorem scf_init (a : DepositAccounts) (magic : UInt32) : SwapCpiFree (depositInit a magic) := by
  unfold depositInit
  refine SwapCpiFree.ite _ (fun _ => ?_) (fun _ => ?_)
  · exact SwapCpiFree.bind (SwapCpiFree.isSigner _) fun _ => SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.zeroWords _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU32 _ _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.pubkeyCopy _ _) fun _ => SwapCpiFree.pubkeyCopy _ _
  · exact SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.pubkeyEq _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.pubkeyEq _ _) fun _ =>
      SwapCpiFree.require _ _

private theorem deposit_init_old {a : DepositAccounts} {s t : SvmState}
    (run : depositInit a (s.readU32 (a.receipt.dataPtr + PvRecOff.magic)) s = .ok () t) :
    s.readU32 (a.receipt.dataPtr + PvRecOff.magic) = 0 ∨
      (s.readU32 (a.receipt.dataPtr + PvRecOff.magic) = MAGIC_PVREC ∧
        readPubkey s (a.receipt.dataPtr + PvRecOff.vault) = accKey s a.vault) := by
  unfold depositInit at run
  split at run
  · rename_i fresh
    exact Or.inl (by simpa only [beq_iff_eq] using fresh)
  · svm_symexec run
    exact Or.inr ⟨hreq, hreq_1⟩

private theorem scf_pricing (data : Ptr) (amount total nav : UInt64) :
    SwapCpiFree (depositPricing data amount total nav) := by
  unfold depositPricing
  refine SwapCpiFree.ite _ (fun _ => ?_) (fun _ => ?_)
  · exact SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.checkedAdd64 _ _) fun _ => SwapCpiFree.pure _
  · exact SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.mulDiv64 _ _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.checkedAdd64 _ _) fun _ =>
      SwapCpiFree.pure _

private theorem deposit_table_spec {a : DepositAccounts} {accs : Ptr} {s t : SvmState}
    (room : MathSpecs.StackRoom s 56)
    (run : depositTable a s = .ok accs t) :
    SymExec.SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 56 ∧ DepositCfg s t ∧
      (t.readU64 (accs + 0) = a.dex ∧ t.readU64 (accs + 8) = a.vaultPfl ∧
        t.readU64 (accs + 16) = a.depositor ∧ t.readU64 (accs + 24) = a.depositorTok ∧
        t.readU64 (accs + 32) = a.mint ∧ t.readU64 (accs + 40) = a.dexVault ∧
        t.readU64 (accs + 48) = a.tokProg) := by
  obtain ⟨lo, hi⟩ := room
  unfold depositTable at run
  svm_symexec run
  subst accs
  refine ⟨by svm_pres_close, hstack, ⟨?_, ?_⟩, by svm_pres_close, by svm_pres_close, by svm_pres_close,
    by svm_pres_close, by svm_pres_close, by svm_pres_close, by svm_pres_close⟩
  · rw [hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
    rfl
  · rw [hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
    rfl

private structure DepositFields (a : DepositAccounts) (s t : SvmState) (minted total : UInt64) : Prop where
  frame : MemStackOr s t (fun x => inSpan a.vault.dataPtr PvOff.size x ∨
    inSpan a.receipt.dataPtr PvRecOff.size x)
  shares : (t.readU64 (a.receipt.dataPtr + PvRecOff.shares)).toNat =
    (if s.readU32 (a.receipt.dataPtr + PvRecOff.magic) == 0 then 0
      else (s.readU64 (a.receipt.dataPtr + PvRecOff.shares)).toNat) + minted.toNat
  pending : t.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
    (if s.readU32 (a.receipt.dataPtr + PvRecOff.magic) == 0 then 0
      else s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares))
  totalRead : t.readU64 (a.vault.dataPtr + PvOff.totalShares) = total
  pendingTotal : t.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) =
    s.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)
  magic : t.readU32 (a.receipt.dataPtr + PvRecOff.magic) = MAGIC_PVREC
  binding : readPubkey t (a.receipt.dataPtr + PvRecOff.vault) = accKey s a.vault
  vaultMagic : t.readU32 (a.vault.dataPtr + PvOff.magic) = s.readU32 (a.vault.dataPtr + PvOff.magic)

private theorem deposit_pre_fields {a : DepositAccounts}
    {s initialized preState priced written staged : SvmState}
    {amount minOut slot nav minted total accs : UInt64}
    (layout : DepositLayout a) (room : MathSpecs.StackRoom s 4000)
    (bound : a.n.toNat ≤ 255) (enough : 10 ≤ a.n.toNat)
    (init : depositInit a (s.readU32 (a.receipt.dataPtr + PvRecOff.magic)) s = .ok () initialized)
    (pre : depositPrefix a amount initialized = .ok (minOut, slot, nav) preState)
    (price : depositPricing a.vault.dataPtr amount (preState.readU64 (a.vault.dataPtr + PvOff.totalShares))
      nav preState = .ok (minted, total) priced)
    (write : pvApplyDepositReceipt a.receipt.dataPtr a.vault.dataPtr
      (s.readU32 (a.receipt.dataPtr + PvRecOff.magic) != 0) slot amount minted total priced = .ok () written)
    (table : depositTable a written = .ok accs staged) :
    DepositFields a s staged minted total ∧ MathSpecs.StackStep s staged 2464 ∧ DepositCfg s staged ∧
      MathSpecs.StackRoom written 56 ∧
      ((s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat = 0 ∧
        DEAD_PV_SHARES.toNat < amount.toNat ∧ minted.toNat = amount.toNat - DEAD_PV_SHARES.toNat ∧
        total.toNat = nav.toNat + amount.toNat ∨
      0 < (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat ∧
        total.toNat = (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat + minted.toNat) := by
  have initSpec := deposit_initialize_frame layout.poolSpan layout.receiptSpan layout.separate layout.poolKey
    layout.ownerKey layout.poolKeySeparate layout.ownerKeySeparate init
  have initSp := initSpec.2.1
  have initHi : initialized.stackSp.toNat ≤ STACK_MEM_HI.toNat := initSp ▸ room.2
  have preSpec := deposit_prefix_spec ⟨initSp ▸ Nat.le_trans (by decide) room.1, initHi⟩ bound enough pre
  have priceRoom : MathSpecs.StackRoom preState 8 :=
    ⟨by
        have := preSpec.2.1.1
        have := room.1
        rw [initSp] at *
        omega, Nat.le_trans preSpec.2.1.2 initHi⟩
  have priceSpec := deposit_pricing_spec priceRoom price
  have before := preSpec.1.trans_same priceSpec.2.1
  have clean {p n : Ptr} (span : SpanValid p n) : AccMemUnchanged initialized priced p n :=
    before.accMemUnchanged (Nat.le_trans initHi span.1) (fun _ _ hit => hit)
  obtain ⟨applySpec, vMagicEq, applySp, applyCpi, applyLinked⟩ :=
    deposit_apply_all layout.receiptSpan layout.poolSpan (spansDisjoint_symm layout.separate) write
  have writtenRoom : MathSpecs.StackRoom written 56 := by
    have := preSpec.2.1.1
    have := priceSpec.1.1
    have := room.1
    rw [initSp] at *
    rw [MathSpecs.StackRoom, applySp]
    exact ⟨by omega, Nat.le_trans priceSpec.1.2 priceRoom.2⟩
  have tab := deposit_table_spec writtenRoom table
  have stagedClean {p n : Ptr} (span : SpanValid p n) : AccMemUnchanged written staged p n :=
    tab.1.accMemUnchanged (Nat.le_trans writtenRoom.2 span.1) (fun _ _ hit => hit)
  have poolClean := initSpec.1.accMemUnchanged layout.poolSpan
    (fun _ hit => not_inSpan_of_spansDisjoint (spansDisjoint_symm layout.separate) hit)
  have preClean : AccMemUnchanged initialized preState a.vault.dataPtr PvOff.size :=
    preSpec.1.accMemUnchanged (Nat.le_trans initHi layout.poolSpan.1) (fun _ _ hit => hit)
  have equation := priceSpec.2.2.2
  rw [← preClean.readU64 layout.poolSpan (off := PvOff.totalShares) (by decide),
    ← poolClean.readU64 layout.poolSpan (off := PvOff.totalShares) (by decide)] at equation
  have c0 := (scf_init a _).preserves_cfg init
  have c2 := (scf_pricing a.vault.dataPtr amount _ nav).preserves_cfg price
  have rc64 (off : Ptr) (fit : off.toNat + 8 ≤ PvRecOff.size.toNat) :=
    ((stagedClean layout.receiptSpan).readU64 layout.receiptSpan (off := off) fit).symm
  have cl64 (off : Ptr) (fit : off.toNat + 8 ≤ PvRecOff.size.toNat) :=
    (clean layout.receiptSpan).readU64 layout.receiptSpan (off := off) fit
  have sp64 (off : Ptr) (fit : off.toNat + 8 ≤ PvOff.size.toNat) :=
    ((stagedClean layout.poolSpan).readU64 layout.poolSpan (off := off) fit).symm
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, writtenRoom,
      equation.imp id (fun later => ⟨later.1, later.2.2.2⟩)⟩
  · have first : MemStackOr s priced (fun x => inSpan a.vault.dataPtr PvOff.size x ∨
        inSpan a.receipt.dataPtr PvRecOff.size x) :=
      (initSpec.1.weaken (fun _ => Or.inr)).then_stack (before.to_memStackOr initHi)
    exact (first.trans_same (applySpec.1.weaken (fun _ hit => hit.symm))).then_stack
      (tab.1.to_memStackOr writtenRoom.2)
  · rw [rc64 PvRecOff.shares (by decide), applySpec.2.1, ← cl64 PvRecOff.shares (by decide), initSpec.2.2.1]
    simp only [apply_ite, UInt64.toNat_zero]
  · rw [rc64 PvRecOff.pendingWithdrawShares (by decide), applySpec.2.2.2.1,
      ← cl64 PvRecOff.pendingWithdrawShares (by decide), initSpec.2.2.2.1]
  · exact (sp64 PvOff.totalShares (by decide)).trans applySpec.2.2.1
  · rw [sp64 PvOff.totalPendingShares (by decide), applySpec.2.2.2.2.1,
      ← (clean layout.poolSpan).readU64 layout.poolSpan (off := PvOff.totalPendingShares) (by decide),
      ← poolClean.readU64 layout.poolSpan (off := PvOff.totalPendingShares) (by decide)]
  · rw [← (stagedClean layout.receiptSpan).readU32 layout.receiptSpan (off := PvRecOff.magic) (by decide),
      applySpec.2.2.2.2.2.1,
      ← (clean layout.receiptSpan).readU32 layout.receiptSpan (off := PvRecOff.magic) (by decide),
      initSpec.2.2.2.2.1]
  · rw [← (stagedClean layout.receiptSpan).readPubkey layout.receiptSpan (off := PvRecOff.vault) (by decide),
      applySpec.2.2.2.2.2.2,
      ← (clean layout.receiptSpan).readPubkey layout.receiptSpan (off := PvRecOff.vault) (by decide),
      initSpec.2.2.2.2.2.1]
  · rw [← (stagedClean layout.poolSpan).readU32 layout.poolSpan (off := PvOff.magic) (by decide), vMagicEq,
      ← (clean layout.poolSpan).readU32 layout.poolSpan (off := PvOff.magic) (by decide),
      ← poolClean.readU32 layout.poolSpan (off := PvOff.magic) (by decide)]
  · have s1 : MathSpecs.StackStep s preState 2400 := by simpa only [MathSpecs.StackStep, initSp] using preSpec.2.1
    have s2 : MathSpecs.StackStep s priced 2408 := MathSpecs.StackStep.trans (k1 := 2400) (k2 := 8) s1 priceSpec.1
    have s3 : MathSpecs.StackStep s written 2408 := by simpa only [MathSpecs.StackStep, applySp] using s2
    exact MathSpecs.StackStep.trans (k1 := 2408) (k2 := 56) s3 tab.2.1
  · exact ⟨tab.2.2.1.1.trans (applyCpi.trans (c2.1.trans (preSpec.2.2.1.trans c0.1))),
      tab.2.2.1.2.trans (applyLinked.trans (c2.2.trans (preSpec.2.2.2.trans c0.2)))⟩

/-- Bootstrap history records the NAV returned by the actual serialized deposit prefix. -/
def VaultDepositDeadWitness (progId vault : Pubkey) (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (hCpi : VerifyCpiHandler) (dead dead' : Nat) : Prop :=
  dead' = dead ∨ ∃ (a : DepositAccounts) (initialized preState : SvmState) (minOut slot nav : UInt64),
    let initial := serializeTxWithCpi c metas signers ix progId hCpi
    DepositAdmission a ACC_MEM_LO initial ∧
    depositInit a (initial.readU32 (a.receipt.dataPtr + PvRecOff.magic)) initial = .ok () initialized ∧
    depositPrefix a (initial.readU64 (a.ix.ptr + 1)) initialized = .ok (minOut, slot, nav) preState ∧
    accKey initial a.vault = vault ∧ vaultTotalShares c vault = 0 ∧ dead' = nav.toNat + DEAD_PV_SHARES.toNat

/-- The compiled successful handler commits the exact receipt and vault share equations. -/
private structure DepositBundleFacts {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (a : DepositAccounts) : Prop where
  slots : DepositSlots b a
  poolOwner : (b.acct 0).owner = progId
  recOwner : (b.acct 1).owner = progId
  poolSize : (b.acct 0).data.size = PvOff.size.toNat
  recSize : (b.acct 1).data.size = PvRecOff.size.toNat
  countBound : a.n.toNat ≤ 255
  wp : TxCommitFrame.WritableSlot b 0
  wr : TxCommitFrame.WritableSlot b 1

theorem deposit_serial_header {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (i : Fin n) {initial : SvmState}
    (nd : b.nonDup i = true) (mem : initial.mem = b.sPre.mem) :
    accKey initial (b.slotPtr i.val) = b.key i ∧ accOwner initial (b.slotPtr i.val) = (b.acct i).owner ∧
      initial.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct i).data.size := by
  have facts := b.slot_hdr_info_of_unchanged nd (fun x _ => congrFun mem.symm x)
  exact ⟨facts.1, facts.2.1, facts.2.2.1⟩

theorem deposit_size_nat {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (i : Fin n) (nd : b.nonDup i = true) :
    (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size := by
  apply UInt64.toNat_ofNat_of_lt'
  change (b.acct i).data.size < 2 ^ 64
  have bound := (b.slot_info nd).2.1
  omega

private theorem deposit_slots_metadata {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {a : DepositAccounts} {initial : SvmState} (b : TxSlotBundle c metas signers ix progId 10)
    (slots : DepositSlots b a) (initialMem : initial.mem = b.sPre.mem)
    (admission : DepositAdmission a ACC_MEM_LO initial) (pid : readPubkey initial a.progId = progId) :
    (b.acct 0).owner = progId ∧ (b.acct 1).owner = progId ∧
      (b.acct 0).data.size = PvOff.size.toNat ∧ (b.acct 1).data.size = PvRecOff.size.toNat ∧
      TxCommitFrame.WritableSlot b 0 ∧ TxCommitFrame.WritableSlot b 1 := by
  have hdr (i : Fin 10) := deposit_serial_header b i (slots.nd i) initialMem
  have sizeNat (i : Fin 10) := deposit_size_nat b i (slots.nd i)
  have h0Len := (hdr 0).2.2
  have h1Len := (hdr 1).2.2
  simp only [Fin.val_zero] at h0Len
  simp only [Fin.val_one] at h1Len
  have writable (i : Fin 10) (flag : initial.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) :
      TxCommitFrame.WritableSlot b i :=
    ⟨slots.nd i, (b.slot_info (slots.nd i)).2.2.2.2.2.2.2.2.1.mp (by
      change initial.mem _ ≠ 0 at flag
      simpa only [initialMem, TxSlotBundle.sPre] using flag)⟩
  exact ⟨(hdr 0).2.1.symm.trans ((slots.pool ▸ admission.poolOwned).trans pid),
    (hdr 1).2.1.symm.trans ((slots.receipt ▸ admission.recOwned).trans pid),
    (sizeNat 0).symm.trans (congrArg UInt64.toNat (h0Len ▸ slots.pool ▸ admission.poolLength)),
    (sizeNat 1).symm.trans (congrArg UInt64.toNat (h1Len ▸ slots.receipt ▸ admission.recLength)),
    writable 0 (slots.pool ▸ admission.wp), writable 1 (slots.receipt ▸ admission.wr)⟩

private theorem deposit_serial_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : DepositAccounts} {initial : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (initialEq : serializeTxWithCpi c metas signers ix progId hCpi = initial)
    (admission : DepositAdmission a ACC_MEM_LO initial) :
    ∃ b : TxSlotBundle c metas signers ix progId 10, DepositBundleFacts b a := by
  obtain ⟨b, slots⟩ := deposit_bundle bounds (initialEq ▸ admission)
  have initialMem : initial.mem = b.sPre.mem := initialEq ▸ rfl
  have pid : readPubkey initial a.progId = progId := by
    rw [slots.program, ← initialEq]
    change readPubkey b.sPre b.progIdPtr = progId
    exact serializeTx_progId_eq c metas signers ix progId bounds
  have countBound : a.n.toNat ≤ 255 := by
    have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
    have parsed := initialEq ▸ admission.parsed
    have eq := congrArg Prod.fst (SvmStep.ok.inj (valid.parseIxOnly_valid.symm.trans parsed)).1
    dsimp only at eq
    rw [← eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64, txAccSpecs_length]
    exact bounds.1
  obtain ⟨poolOwner, recOwner, poolSize, recSize, wp, wr⟩ :=
    deposit_slots_metadata b slots initialMem admission pid
  exact ⟨b, slots, poolOwner, recOwner, poolSize, recSize, countBound, wp, wr⟩

private theorem deposit_pre_data_eq {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (i : Fin 10) {initial : SvmState}
    (nd : b.nonDup i = true) (mem : initial.mem = b.sPre.mem) :
    (b.acct i).data = readByteArray initial (b.dataPtr i.val) (b.acct i).data.size := by
  apply byteArray_ext_of_read_eq (readByteArray_size ..).symm
  intro off fit
  rw [byteArrayRead_readByteArray _ _ _ _ fit]
  exact ((b.slot_info nd).2.2.2.2.2.2.2.2.2 off fit).symm.trans (congrFun mem.symm _)

private theorem deposit_post_data_eq {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (i : Fin 10) {staged t : SvmState}
    (nd : b.nonDup i = true) (post : TxCommitFrame.SlotReadback b t i)
    (bytes : AccMemUnchanged staged t (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size)) :
    ((commitTx c metas signers t).acctOrEmpty (b.key i)).data =
      readByteArray staged (b.dataPtr i.val) (b.acct i).data.size := by
  rw [post.data_eq]
  apply byteArray_ext_of_read_eq (by rw [readByteArray_size, readByteArray_size])
  intro off fit
  rw [readByteArray_size] at fit
  rw [byteArrayRead_readByteArray _ _ _ _ fit, byteArrayRead_readByteArray _ _ _ _ fit]
  have sizeNat := deposit_size_nat b i nd
  have off64 : (UInt64.ofNat off).toNat = off := UInt64.toNat_ofNat_of_lt' (by
    have := (b.slot_info nd).2.1
    change off < 2 ^ 64
    omega)
  apply (bytes _ ?_).symm
  rw [inSpan, sizeNat, u64_add_toNat_noWrap (by
    have := post.span_valid.2
    omega), off64]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left fit _⟩

private theorem deposit_cpi_bridge {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : DepositAccounts} {b : TxSlotBundle c metas signers ix progId 10}
    (bundle : DepositBundleFacts b a)
    {initial written staged t : SvmState} {minted total amount accs : UInt64}
    (bounds : AgaveTxBounds c metas signers ix) (_env : CpiAgaveStrict progId hCpi)
    (initialMem : initial.mem = (serializeTx c metas signers ix progId).mem)
    (initialEnv : CpiAgaveStrict progId initial.cpiHandler)
    (initialLinked : initial.linkedCalleeProgs = [])
    (room : MathSpecs.StackRoom initial 4000)
    (fields : DepositFields a initial staged minted total)
    (step : MathSpecs.StackStep initial staged 2464) (cfg : DepositCfg initial staged)
    (tableRoom : MathSpecs.StackRoom written 56) (tableRun : depositTable a written = .ok accs staged)
    (cpi : cpiVaultTransfer7 a.percProg accs IxOp.depositCollateral amount 0 0 0 0 0 staged = .ok () t) :
    (TxCommitFrame.SlotReadback b t 0 ∧
      AccMemUnchanged staged t (b.dataPtr 0) (UInt64.ofNat (b.acct 0).data.size)) ∧
    (TxCommitFrame.SlotReadback b t 1 ∧
      AccMemUnchanged staged t (b.dataPtr 1) (UInt64.ofNat (b.acct 1).data.size)) ∧
    (∀ k, k ≠ b.key 0 → k ≠ b.key 1 →
      (VaultRecBound progId pool (commitTx c metas signers t) k ↔ VaultRecBound progId pool c k)) ∧
    (∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → c.accts k = some a → a.owner = progId →
      ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) := by
  have sl := bundle.slots
  have poolFits := Nat.le_of_eq bundle.poolSize.symm
  have recFits := Nat.le_of_eq bundle.recSize.symm
  have dirtyInitial : MemStackOr initial staged (b.inDirtyDataSlots [0, 1]) := by
    apply fields.frame.weaken
    intro x hit
    rw [sl.pool, sl.receipt] at hit
    rcases hit with hit | hit
    · exact ⟨0, by simp, sl.nd 0, hit.1, Nat.lt_of_lt_of_le hit.2
        (Nat.add_le_add_left (Nat.le_trans poolFits (Nat.le_add_right _ _)) _)⟩
    · exact ⟨1, by simp, sl.nd 1, hit.1, Nat.lt_of_lt_of_le hit.2
        (Nat.add_le_add_left (Nat.le_trans recFits (Nat.le_add_right _ _)) _)⟩
  have headers (i : Fin 10) (_ : b.nonDup i = true) : AccMemUnchanged b.sPre staged (b.slotPtr i.val) 88 :=
    b.hdr_unchanged_of_inDirtyDataSlots (fun x out => (dirtyInitial x out).trans (congrFun initialMem x)) (sl.nd i)
  have mapped : ∀ v ∈ [a.dex, a.vaultPfl, a.depositor, a.depositorTok, a.mint, a.dexVault, a.tokProg],
      ∃ i : Fin 10, b.nonDup i = true ∧ v = b.slotPtr i.val := by
    intro v member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨4, sl.nd 4, sl.dex⟩
    · exact ⟨5, sl.nd 5, sl.pfl⟩
    · exact ⟨2, sl.nd 2, sl.owner⟩
    · exact ⟨3, sl.nd 3, sl.token⟩
    · exact ⟨6, sl.nd 6, sl.mint⟩
    · exact ⟨7, sl.nd 7, sl.vault⟩
    · exact ⟨8, sl.nd 8, sl.tokProg⟩
  have mems v (member : v ∈ [a.dex, a.vaultPfl, a.depositor, a.depositorTok, a.mint, a.dexVault, a.tokProg]) :
      inAccMem v 88 := by
    obtain ⟨i, canon, rfl⟩ := mapped v member
    exact (WireAuto.CpiBufAuto.inAccMem_slot canon).mono (by omega)
  have stagedRoom : MathSpecs.StackRoom staged 1209 :=
    ⟨by
        have := step.1
        have := room.1
        omega, Nat.le_trans step.2 room.2⟩
  have table := (deposit_table_spec tableRoom tableRun).2.2.2
  have nz : (1208 : UInt64) < staged.stackSp := UInt64.lt_iff_toNat_lt.mpr (by
    have := stagedRoom.1
    change 1208 < staged.stackSp.toNat
    omega)
  let entries := Percolator.Verify.AbstractVaultWithdrawCpi.vtEntries
    a.dex a.vaultPfl a.depositor a.depositorTok a.mint a.dexVault a.tokProg
  let L : CpiBufLayout := ⟨staged.stackSp - 1208, staged.stackSp - 1208 + 40,
    staged.stackSp - 1208 + 280, entries,
    [a.dex, a.vaultPfl, a.depositor, a.depositorTok, a.mint, a.dexVault, a.tokProg], 0, 0⟩
  obtain ⟨u, wire, signed, _, wireCfg, op, frame⟩ := deposit_cpi_decode
    (stagedRoom.mono (by decide)) nz mems table cpi
  have direct : cpiModeOf u (L.call.inv u) = .direct := by
    simp only [cpiModeOf, wireCfg.2.2, cfg.2, initialLinked, List.contains_nil, Bool.false_eq_true, ite_false]
  have programWindow : AccWindow a.percProg := by
    rw [sl.core]
    exact AccWindow.of_inAccMem ((WireAuto.CpiBufAuto.inAccMem_slot (sl.nd 9)).mono (by
      change 88 ≤ 88 + (b.acct 9).data.size + ABI.maxPermittedDataIncrease.toNat
      omega))
  have envU : CpiAgaveStrict progId u.cpiHandler := wire.handler ▸ cfg.1 ▸ initialEnv
  have foreign : accKey staged a.percProg ≠ progId := by
    have noSelf := envU.noSelf u.mem _ (CpiInvokeAuto.proposal _ u) signed.success
    have key := wire.programKey_window programWindow stagedRoom.2
    change readPubkey { mem := u.mem } _ = accKey staged a.percProg at key
    change readPubkey { mem := u.mem } _ ≠ progId at noSelf
    rwa [key] at noSelf
  have ownedRb (j : Fin 10) (wj : TxCommitFrame.WritableSlot b j) (oj : (b.acct j).owner = progId) :=
    cpi_noncallee_readback b j wire frame stagedRoom.2 wj headers mapped programWindow (by
      rw [(b.slot_hdr_info_of_unchanged wj.1 (headers j wj.1)).2.1, oj]
      exact Ne.symm foreign) direct
  have preMem : MemStackOr initial staged (fun x => inSpan (b.dataPtr 0) PvOff.size x ∨
      inSpan (b.dataPtr 1) PvRecOff.size x) := by
    simpa only [sl.pool, sl.receipt, TxSlotBundle.dataPtr] using fields.frame
  have preFrame := deposit_pre_commit_frame (sl.nd 0) (sl.nd 1) poolFits recFits initialMem preMem
  have cpiFrame := wire.frameSlots signed b stagedRoom.2 (dirty := List.range 10) (fun v member _ _ => by
    obtain ⟨i, canon, eq⟩ := mapped v member
    exact ⟨i, List.mem_range.mpr i.isLt, canon, eq,
      eq ▸ (b.slot_hdr_info_of_unchanged canon (headers i canon)).2.2.1⟩)
  have outside : AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun key => ∃ i : Fin 10, key = b.key i) := by
    apply AgaveAuto.accountFrame_of_avoid bounds initialMem (preMem.trans cpiFrame)
    apply AgaveAuto.SlotsAvoid.union
    · have avoid := deposit_pre_slots_avoid b (sl.nd 0) (sl.nd 1) poolFits recFits
      exact fun j hj canon clean x hit dirty =>
        avoid j hj canon (fun eq => clean (eq.elim (fun eq => ⟨0, eq⟩) (fun eq => ⟨1, eq⟩))) x hit dirty
    · exact AgaveAuto.SlotsAvoid.of_dirtySlots (fun i _ => ⟨i, rfl⟩)
  refine ⟨ownedRb 0 bundle.wp bundle.poolOwner, ownedRb 1 bundle.wr bundle.recOwner,
    cpi_other_accounts (layout := vaultReceiptLayout) b 0 1 (by decide) sl.nd headers preFrame outside ?_⟩
  intro j writable
  by_cases owned : (b.acct j).owner = progId
  · exact Or.inl (ownedRb j writable owned)
  by_cases notCallee : accOwner staged (b.slotPtr j.val) ≠ accKey staged a.percProg
  · exact Or.inl (cpi_noncallee_readback b j wire frame stagedRoom.2 writable headers mapped
      programWindow notCallee direct)
  by_cases allowed : ∃ p, expectedCpiInfo staged p (b.slotPtr j.val) ∈ (L.call.inv u).infos ∧
      cpiMetaAllowsWrite u.mem (L.call.inv u) (expectedCpiInfo staged p (b.slotPtr j.val)) = true
  · obtain ⟨p, member, wrj⟩ := allowed
    have mem : inAccMem (b.slotPtr j.val) 88 := (WireAuto.CpiBufAuto.inAccMem_slot writable.1).mono (by omega)
    have calleeOwned := wire.owned_of_accOwner stagedRoom.2 (AccWindow.of_inAccMem mem)
      programWindow (Classical.not_not.mp notCallee)
    have header : AccMemUnchanged b.sPre u (b.slotPtr j.val) 88 := fun x hx => by
      have lower := (b.slot_info writable.1).1
      have st : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have := stagedRoom.2
      have hge : (b.slotPtr j.val).toNat ≤ x.toNat := hx.1
      exact (headers j writable.1 x hx).trans (wire.above x (by omega)).symm
    refine Or.inr ⟨owned, fun ⟨a', lookup, assigned, _, magic, _⟩ => ?_⟩
    have zero := deposit_cpi_commit_zero b j writable.1 header envU signed.run
      (vault_deposit_cpi_default_rejects wire.dataLen op) member wrj calleeOwned rfl rfl rfl
      (b.slot_hdr_info_of_unchanged writable.1 (headers j writable.1)).2.2.1 owned lookup assigned
    change byteArrayReadU32 a'.data 0 = MAGIC_PVREC at magic
    rw [zero] at magic
    exact (by decide : (0 : UInt32) ≠ MAGIC_PVREC) magic
  · exact Or.inl (cpi_readonly_readback b j wire signed stagedRoom.2 writable headers mapped
      (fun p member wrj => allowed ⟨p, member, wrj⟩))

private theorem deposit_ledger_commit {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {keys : List Pubkey} {dead : Nat}
    {a : DepositAccounts} {b : TxSlotBundle c metas signers ix progId 10}
    (bundle : DepositBundleFacts b a)
    {initial initialized staged t : SvmState} {minted total nav amount : UInt64}
    (initialMem : initial.mem = b.sPre.mem)
    (poolFits : PvOff.size.toNat ≤ (b.acct 0).data.size)
    (recFits : PvRecOff.size.toNat ≤ (b.acct 1).data.size)
    (admission : DepositAdmission a ACC_MEM_LO initial)
    (init : depositInit a (initial.readU32 (a.receipt.dataPtr + PvRecOff.magic)) initial = .ok () initialized)
    (fields : DepositFields a initial staged minted total)
    (equation : (initial.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat = 0 ∧
        DEAD_PV_SHARES.toNat < amount.toNat ∧ minted.toNat = amount.toNat - DEAD_PV_SHARES.toNat ∧
        total.toNat = nav.toNat + amount.toNat ∨
      0 < (initial.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat ∧
        total.toNat = (initial.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat + minted.toNat)
    (keyPool : accKey initial a.vault = b.key 0)
    (poolRead : TxCommitFrame.SlotReadback b t 0)
    (poolBytes : AccMemUnchanged staged t (b.dataPtr 0) (UInt64.ofNat (b.acct 0).data.size))
    (recRead : TxCommitFrame.SlotReadback b t 1)
    (recBytes : AccMemUnchanged staged t (b.dataPtr 1) (UInt64.ofNat (b.acct 1).data.size))
    (identity : ∀ k, k ≠ b.key 0 → k ≠ b.key 1 →
      (VaultRecBound progId vault (commitTx c metas signers t) k ↔ VaultRecBound progId vault c k))
    (owned : ∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → c.accts k = some a → a.owner = progId →
      ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead' (commitTx c metas signers t) ∧
      (dead = 0 ∨ dead' = dead) ∧
      vaultPendingSum (commitTx c metas signers t) keys' = vaultPendingSum c keys ∧
      dead' = if b.key 0 = vault then
        deadAfterDeposit DEAD_PV_SHARES.toNat (vaultTotalShares c vault) nav.toNat dead else dead := by
  have sl := bundle.slots
  have epoolData : a.vault.dataPtr = b.dataPtr 0 := congrArg AccountView.dataPtr sl.pool
  have erecData : a.receipt.dataPtr = b.dataPtr 1 := congrArg AccountView.dataPtr sl.receipt
  have prePool := deposit_pre_data_eq b 0 (sl.nd 0) initialMem
  have preRec := deposit_pre_data_eq b 1 (sl.nd 1) initialMem
  have poolData := deposit_post_data_eq b 0 (sl.nd 0) poolRead poolBytes
  have recData := deposit_post_data_eq b 1 (sl.nd 1) recRead recBytes
  have poolFit := poolRead.span_valid.2
  have recFit := recRead.span_valid.2
  simp only [Fin.val_zero] at prePool poolData poolFit
  simp only [Fin.val_one] at preRec recData recFit
  have rd64 {d : ByteArray} {s : SvmState} {p : Ptr} {sz : Nat}
      (deq : d = readByteArray s p sz) (nw : p.toNat + sz < 2 ^ 64) (off : Ptr) (fit : off.toNat + 8 ≤ sz) :
      byteArrayReadU64 d off.toNat = s.readU64 (p + off) := by
    rw [deq, byteArrayReadU64_readByteArray _ _ _ _ fit (by omega), UInt64.ofNat_toNat]
  have rd32 {d : ByteArray} {s : SvmState} {p : Ptr} {sz : Nat}
      (deq : d = readByteArray s p sz) (nw : p.toNat + sz < 2 ^ 64) (off : Ptr) (fit : off.toNat + 4 ≤ sz) :
      byteArrayReadU32 d off.toNat = s.readU32 (p + off) := by
    rw [deq, byteArrayReadU32_readByteArray _ _ _ _ fit (by omega), UInt64.ofNat_toNat]
  have rdPk {d : ByteArray} {s : SvmState} {p : Ptr} {sz : Nat}
      (deq : d = readByteArray s p sz) (nw : p.toNat + sz < 2 ^ 64) (off : Ptr) (fit : off.toNat + 32 ≤ sz) :
      byteArrayReadPubkey d off.toNat = readPubkey s (p + off) := by
    rw [deq, byteArrayReadPubkey_readByteArray _ _ _ _ fit (by omega), UInt64.ofNat_toNat]
  have magicRead := (rd32 preRec (by omega) PvRecOff.magic (Nat.le_trans (by decide) recFits)).symm
  have magicReadZero : initial.readU32 (b.dataPtr 1 + 0) = byteArrayReadU32 (b.acct 1).data 0 := magicRead
  have sharesRead := (rd64 preRec (by omega) PvRecOff.shares (Nat.le_trans (by decide) recFits)).symm
  have pendingRead := (rd64 preRec (by omega) PvRecOff.pendingWithdrawShares
    (Nat.le_trans (by decide) recFits)).symm
  have bindingRead := (rdPk preRec (by omega) PvRecOff.vault (Nat.le_trans (by decide) recFits)).symm
  have totalRead := (rd64 prePool (by omega) PvOff.totalShares (Nat.le_trans (by decide) poolFits)).symm
  have queueRead := (rd64 prePool (by omega) PvOff.totalPendingShares (Nat.le_trans (by decide) poolFits)).symm
  have oldReceipt := deposit_init_old init
  rw [erecData, keyPool, magicRead, bindingRead] at oldReceipt
  apply vault_deposit_ledger_cases (target := b.key 0) (rec := b.key 1) (minted := minted.toNat)
    (nav := nav.toNat) (amount := amount.toNat) inv poolFits (poolRead.data_size_eq ▸ poolFits)
  · intro _
    refine ⟨_, poolRead.lookup, poolRead.owner_eq.trans bundle.poolOwner,
      poolRead.data_size_eq.trans bundle.poolSize, ?_⟩
    change byteArrayReadU32 ((commitTx c metas signers t).acctOrEmpty (b.key 0)).data PvOff.magic.toNat = MAGIC_PVAULT
    rw [rd32 poolData (by omega) PvOff.magic (Nat.le_trans (by decide) poolFits)]
    simpa only [epoolData, Fin.val_zero] using fields.vaultMagic.trans admission.poolMagic
  · exact bundle.recSize
  · rcases oldReceipt with zero | valid
    · exact Or.inl zero
    · cases lookup : c.accts (b.key 1) with
      | none =>
        have zero : (b.acct 1).data.size = 0 := by
          change (c.acctOrEmpty (b.key 1)).data.size = 0
          simp [Chain.acctOrEmpty, lookup]
        have hne : (b.acct 1).data.size ≠ 0 := by
          rw [bundle.recSize]
          decide
        exact (hne zero).elim
      | some old =>
        have oldAccount : b.acct 1 = old := AgaveAuto.acctOrEmpty_eq_of_lookup lookup
        exact Or.inr ⟨old, lookup, oldAccount ▸ bundle.recOwner, oldAccount ▸ bundle.recSize,
          oldAccount ▸ valid.1, oldAccount ▸ valid.2⟩
  · refine ⟨_, recRead.lookup, recRead.owner_eq.trans bundle.recOwner,
      recRead.data_size_eq.trans bundle.recSize, ?_, ?_⟩
    · change byteArrayReadU32 ((commitTx c metas signers t).acctOrEmpty (b.key 1)).data PvRecOff.magic.toNat =
        MAGIC_PVREC
      rw [rd32 recData (by omega) PvRecOff.magic (Nat.le_trans (by decide) recFits)]
      simpa only [erecData, Fin.val_one] using fields.magic
    · change byteArrayReadPubkey ((commitTx c metas signers t).acctOrEmpty (b.key 1)).data PvRecOff.vault.toNat =
        b.key 0
      rw [rdPk recData (by omega) PvRecOff.vault (Nat.le_trans (by decide) recFits)]
      simpa only [erecData, Fin.val_one] using fields.binding.trans keyPool
  · exact identity
  · exact owned
  · unfold vaultSharesOf
    rw [rd64 recData (by omega) PvRecOff.shares (Nat.le_trans (by decide) recFits)]
    simpa only [erecData, magicReadZero, Fin.val_one, sharesRead, beq_iff_eq,
      TxSlotBundle.acct, PvRecOff.magic, UInt64.reduceToNat] using fields.shares
  · unfold vaultPendingOf
    rw [rd64 recData (by omega) PvRecOff.pendingWithdrawShares (Nat.le_trans (by decide) recFits)]
    simpa only [erecData, magicReadZero, Fin.val_one, pendingRead, beq_iff_eq,
      apply_ite, UInt64.toNat_zero, TxSlotBundle.acct, PvRecOff.magic, UInt64.reduceToNat]
      using congrArg UInt64.toNat fields.pending
  · unfold vaultTotalPendingShares
    rw [rd64 poolData (by omega) PvOff.totalPendingShares (Nat.le_trans (by decide) poolFits)]
    simpa only [epoolData, queueRead, Fin.val_zero, TxSlotBundle.acct]
      using congrArg UInt64.toNat fields.pendingTotal
  · unfold vaultTotalShares
    rw [rd64 poolData (by omega) PvOff.totalShares (Nat.le_trans (by decide) poolFits)]
    have totalWritten : staged.readU64 (b.dataPtr 0 + PvOff.totalShares) = total := by
      simpa only [epoolData, Fin.val_zero] using fields.totalRead
    rw [totalWritten]
    simpa only [epoolData, totalRead, Fin.val_zero, TxSlotBundle.acct] using equation

theorem deposit_success_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (run : handleDepositVault ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead' (commitTx c metas signers t) ∧
      (dead = 0 ∨ dead' = dead) ∧ vaultPendingSum (commitTx c metas signers t) keys' = vaultPendingSum c keys ∧
      VaultDepositDeadWitness progId vault c metas signers ix hCpi dead dead' := by
  generalize initialEq : serializeTxWithCpi c metas signers ix progId hCpi = initial at run
  have initialMem : initial.mem = (serializeTx c metas signers ix progId).mem := initialEq ▸ rfl
  have room : MathSpecs.StackRoom initial 4000 :=
    ⟨initialEq ▸ (by decide : 4000 ≤ STACK_MEM_HI.toNat), initialEq ▸ Nat.le_refl _⟩
  obtain ⟨a, admission, body⟩ := deposit_handler_split run
  obtain ⟨b, bundle⟩ := deposit_serial_bundle bounds initialEq admission
  have sl := bundle.slots
  have poolFits := Nat.le_of_eq bundle.poolSize.symm
  have recFits := Nat.le_of_eq bundle.recSize.symm
  obtain ⟨initialized, preState, priced, written, staged, minOut, slot, nav, minted, total, accs,
    init, pre, price, write, tableRun, cpi⟩ := deposit_body_split body
  have layout := deposit_bundle_layout b sl.nd sl.pool sl.receipt sl.owner poolFits recFits
  obtain ⟨fields, step, cfg, tableRoom, equation⟩ := deposit_pre_fields layout room bundle.countBound
    admission.count init pre price write tableRun
  obtain ⟨⟨poolRead, poolBytes⟩, ⟨recRead, recBytes⟩, identity, owned⟩ :=
    deposit_cpi_bridge (pool := vault) bundle bounds env initialMem (initialEq ▸ env) (initialEq ▸ rfl)
      room fields step cfg tableRoom tableRun cpi
  have keyPool : accKey initial a.vault = b.key 0 :=
    sl.pool ▸ (deposit_serial_header b 0 (sl.nd 0) initialMem).1
  obtain ⟨ks, d, ledger, fixed, queue, exactDead⟩ :=
    deposit_ledger_commit bundle initialMem poolFits recFits admission init fields equation
      keyPool poolRead poolBytes recRead recBytes identity owned inv
  refine ⟨ks, d, ledger, fixed, queue, ?_⟩
  by_cases tracked : b.key 0 = vault
  · by_cases first : vaultTotalShares c vault = 0
    · refine Or.inr ⟨a, initialized, preState, minOut, slot, nav, ?_⟩
      dsimp only
      rw [initialEq]
      exact ⟨admission, init, pre, keyPool.trans tracked, first,
        by simpa only [tracked, ite_true, deadAfterDeposit, first] using exactDead⟩
    · exact Or.inl (by simpa only [tracked, ite_true, deadAfterDeposit, first, ite_false] using exactDead)
  · exact Or.inl (by simpa only [tracked, ite_false] using exactDead)

/-- Compiled opcode 2 preserves the vault ledger, the pending sum, and the exact bootstrap reserve. -/
theorem vault_compiled_deposit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 2)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead'
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) ∧
      (dead = 0 ∨ dead' = dead) ∧
      vaultPendingSum (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) keys' =
        vaultPendingSum c keys ∧ VaultDepositDeadWitness progId vault c metas signers ix hCpi dead dead' := by
  cases handler : handleDepositVault ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error post =>
    rw [vault_compiled_deposit_revert bounds nonempty opcode handler]
    exact ⟨keys, dead, inv, Or.inr rfl, rfl, Or.inl rfl⟩
  | ok result post =>
    cases result
    have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
    have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
    simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
    unfold executeChainTxnWithCpi
    dsimp only
    cases dispatched : PercolatorVault.dispatch ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix progId hCpi) with
    | err error state => exact ⟨keys, dead, inv, Or.inr rfl, rfl, Or.inl rfl⟩
    | ok result state =>
      cases result
      have selected := vault_dispatch_deposit_run parsed read dispatched
      rw [handler] at selected
      cases selected
      exact deposit_success_preserves bounds env handler inv

/-- Successful bootstrap reserves its actual pre-deposit NAV plus DEAD_PV_SHARES. -/
theorem vault_compiled_deposit_bootstrap_exact {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 2)
    (inv : VaultShareLedgerInv progId vault keys dead c) (first : vaultTotalShares c vault = 0)
    (bootstrapped : vaultTotalShares
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) vault ≠ 0) :
    ∃ (keys' : List Pubkey) (a : DepositAccounts) (initialized preState : SvmState) (minOut slot nav : UInt64),
      let initial := serializeTxWithCpi c metas signers ix progId hCpi
      VaultShareLedgerInv progId vault keys' (nav.toNat + DEAD_PV_SHARES.toNat)
        (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) ∧
      DepositAdmission a ACC_MEM_LO initial ∧
      depositInit a (initial.readU32 (a.receipt.dataPtr + PvRecOff.magic)) initial = .ok () initialized ∧
      depositPrefix a (initial.readU64 (a.ix.ptr + 1)) initialized = .ok (minOut, slot, nav) preState ∧
      accKey initial a.vault = vault := by
  obtain ⟨ks, d, ledger, _, _, history⟩ := vault_compiled_deposit_preserves bounds env nonempty opcode inv
  have zero : dead = 0 := by
    have total := inv.totalShares_eq
    omega
  rcases history with equal | bootstrap
  · have phase := ledger.phase
    rw [equal, zero] at phase
    rcases phase with virgin | reserved
    · exact False.elim (bootstrapped virgin.2)
    · have minimum : DEAD_PV_SHARES.toNat = 1000 := by decide
      omega
  · obtain ⟨a, initialized, preState, minOut, slot, nav, admission, init, pre, tracked, _, exactDead⟩ := bootstrap
    rw [exactDead] at ledger
    exact ⟨ks, a, initialized, preState, minOut, slot, nav, ledger, admission, init, pre, tracked⟩

/-- The compiled bootstrap witness gives the exact reserve, and exactly 1000 at zero NAV. -/
theorem vault_compiled_deposit_bootstrap_dead_shares {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 2)
    (inv : VaultShareLedgerInv progId vault keys dead c) (first : vaultTotalShares c vault = 0)
    (bootstrapped : vaultTotalShares
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) vault ≠ 0) :
    ∃ (keys' : List Pubkey) (dead' : Nat) (a : DepositAccounts) (initialized preState : SvmState)
        (minOut slot nav : UInt64),
      let initial := serializeTxWithCpi c metas signers ix progId hCpi
      VaultShareLedgerInv progId vault keys' dead'
        (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) ∧
      dead' = nav.toNat + DEAD_PV_SHARES.toNat ∧ (nav = 0 → dead' = 1000) ∧
      DepositAdmission a ACC_MEM_LO initial ∧
      depositInit a (initial.readU32 (a.receipt.dataPtr + PvRecOff.magic)) initial = .ok () initialized ∧
      depositPrefix a (initial.readU64 (a.ix.ptr + 1)) initialized = .ok (minOut, slot, nav) preState ∧
      accKey initial a.vault = vault := by
  obtain ⟨ks, a, initialized, preState, minOut, slot, nav, ledger, admission, init, pre, tracked⟩ :=
    vault_compiled_deposit_bootstrap_exact bounds env nonempty opcode inv first bootstrapped
  refine ⟨ks, nav.toNat + DEAD_PV_SHARES.toNat, a, initialized, preState, minOut, slot, nav,
    ledger, rfl, ?_, admission, init, pre, tracked⟩
  intro zero
  rw [zero]
  decide

/-- The aggregate pending-share word is unchanged by every compiled deposit, including rollback. -/
theorem vault_compiled_deposit_pending_unchanged {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 2)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    vaultTotalPendingShares
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) vault =
        vaultTotalPendingShares c vault := by
  obtain ⟨_, _, after, _, pending, _⟩ := vault_compiled_deposit_preserves bounds env nonempty opcode inv
  exact deposit_total_pending_exact inv after pending

/-- Once bootstrapped, compiled deposits preserve the exact dead-share amount. -/
theorem vault_compiled_deposit_dead_immutable {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 2)
    (inv : VaultShareLedgerInv progId vault keys dead c) (bootstrapped : dead ≠ 0) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  obtain ⟨ks, d, ledger, fixed, _⟩ := vault_compiled_deposit_preserves bounds env nonempty opcode inv
  rcases fixed with zero | equal
  · exact False.elim (bootstrapped zero)
  · exact ⟨ks, equal ▸ ledger⟩

end Percolator.Verify.TypedShareLedgerVaultDeposit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedShareLedgerVaultDeposit."
