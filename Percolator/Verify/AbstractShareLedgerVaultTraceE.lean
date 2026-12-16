import Percolator.Verify.AbstractShareLedgerVaultTraceD
namespace Percolator.Verify.AbstractShareLedgerVaultTrace
open LeanSVM LeanSVM.Verify Percolator LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultTakeover Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open Percolator.Verify.AbstractShareLedgerVaultDeposit Percolator.Verify.AbstractShareLedgerVaultWithdraw
open Percolator.Verify.AbstractShareLedgerVaultWithdrawCommit Percolator.Verify.AbstractShareLedgerVaultWithdrawFinal
open LeanSVM.Verify.TxCommitFrame
/-- Shared tail of Op 3 and Op 9 from the receipt update `hwB2`: the burn of `burn` shares booked on the
    vault and the receipt, then the optional Core payment, preserve the receipt ledger and exact dead shares. -/
theorem withdraw_tail_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs}
    {burn payout mk nm : UInt64} {initial clocked queuedState valued aligned booked t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi bounds) hCpi)
    (inv : VaultShareLedgerInv progId vault keys dead c)
    (b : TxSlotBundle c metas signers ix progId 11) (nd : ∀ i, b.nonDup i = true)
    (bindings : [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
      a.mint, a.dexVault, a.tokProg, a.percProg] =
      [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10])
    (poolOwner : (b.acct 0).owner = progId) (recOwner : (b.acct 1).owner = progId)
    (poolSize : (b.acct 0).data.size = PvOff.size.toNat)
    (recSize : (b.acct 1).data.size = PvRecOff.size.toNat) (wp : WritableSlot b 0) (wr : WritableSlot b 1)
    (vspan : SpanValid a.vault.dataPtr PvOff.size) (rspan : SpanValid a.receipt.dataPtr PvRecOff.size)
    (recFull : SpanValid a.receipt 240) (ownSpan : SpanValid a.owner 88)
    (dataDisj : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size)
    (recOwnDisj : spansDisjoint a.receipt 240 a.owner 88) (vaultRecGeom : spansDisjoint a.vault 392 a.receipt 240)
    (vaultOwnGeom : spansDisjoint a.vault 392 a.owner 88)
    (initialEq : serializeTxWithCpi c metas signers ix progId hCpi = initial)
    (initialFrame : MemStackOr b.sPre initial (fun _ => False))
    (oldMagic : b.sPre.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC)
    (oldBinding : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.vault) = b.key 0)
    (vaultMagic : initial.readU32 (a.vault.dataPtr + PvOff.magic) = MAGIC_PVAULT)
    (clockFrame : MemStackOr initial clocked (fun _ => False)) (clockCfg : DepositCfg initial clocked)
    (queueFrame : MemStackOr clocked queuedState (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8))
    (freshFrame' : MemStackOr queuedState valued (fun _ => False))
    (alignFrame' : MemStackOr valued aligned (fun _ => False)) (alignCfg : DepositCfg clocked aligned)
    (b1Frame : MemStackOr aligned booked (fun x => inSpan (a.vault.dataPtr + PvOff.totalShares) 8 x ∨
      inSpan (a.receipt.dataPtr + PvRecOff.cumShareSlots) 16 x)) (b1Cfg : DepositCfg aligned booked)
    (bookedLo : 1273 ≤ booked.stackSp.toNat) (bookedHi : booked.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (queueTotal : (queuedState.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)).toNat =
      (clocked.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)).toNat -
        min burn.toNat (clocked.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)).toNat)
    (covered : burn ≤ aligned.readU64 (a.receipt.dataPtr + PvRecOff.shares))
    (totalCovered : burn ≤ aligned.readU64 (a.vault.dataPtr + PvOff.totalShares))
    (totalWritten : booked.readU64 (a.vault.dataPtr + PvOff.totalShares) =
      aligned.readU64 (a.vault.dataPtr + PvOff.totalShares) - burn) (fitCount : 11 + nm.toNat ≤ metas.length)
    (cursor : 0 < nm → ∃ w, MemStackOr clocked w (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
      AccountView.nextCursor a.percProg w = .ok mk w)
    (pflLength : ∃ w, MemStackOr clocked w (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
      w.readU64 (a.vaultPfl + ABI.accDataLenOffset) = PflOff.size)
    (b2Run : Percolator.Verify.AbstractVaultWithdrawExists.hwB2 a burn
      (aligned.readU64 (a.receipt.dataPtr + PvRecOff.shares)) payout mk nm booked = .ok () t) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead (commitTx c metas signers t) := by
  have fixed := bindings
  simp only [List.cons.injEq, and_true] at fixed
  obtain ⟨ev, er, eo, ed, ex, epfl, ea, em, edv, et, ep⟩ := fixed
  rw [Percolator.Verify.AbstractVaultWithdrawExists.hwB2] at b2Run
  obtain ⟨_, u, applyRun, cpiRun⟩ := (bind_ok_iff ..).mp b2Run
  have b2Frame := withdraw_receipt_frame_shared recFull ownSpan recOwnDisj (by omega) (by omega) applyRun
  obtain ⟨plainB2, b2Stack⟩ := Percolator.Verify.AbstractVaultWithdrawExists.app_pl
    a.receipt a.owner _ _ booked () u (by omega) applyRun
  have b2Cfg : DepositCfg booked u := by
    obtain ⟨mem, stackPtr, rfl⟩ := plainB2
    exact ⟨rfl, rfl⟩
  have b2Lo := b2Stack.1
  have b2Hi := b2Stack.2
  have dirty (i : Fin 11) (member : i ∈ ([0, 1] : List (Fin 11))) (off len : UInt64)
      (fit : off.toNat + len.toNat ≤ (b.acct i).data.size) {x : Ptr}
      (hit : inSpan (b.dataPtr i.val + off) len x) : withdrawFootprint b x :=
    Or.inl (in_dirtyData member (nd i) fit hit)
  have queueWide : MemStackOr clocked queuedState (withdrawFootprint b) := by
    apply queueFrame.weaken
    intro x hit
    rw [ev] at hit
    exact dirty 0 (by simp) PvOff.totalPendingShares 8 (by
      rw [poolSize]
      decide) hit
  have b1Wide : MemStackOr aligned booked (withdrawFootprint b) := by
    apply b1Frame.weaken
    intro x hit
    rcases hit with total | accrual
    · rw [ev] at total
      exact dirty 0 (by simp) PvOff.totalShares 8 (by
        rw [poolSize]
        decide) total
    · rw [er] at accrual
      exact dirty 1 (by simp) PvRecOff.cumShareSlots 16 (by
        rw [recSize]
        decide) accrual
  have b2Wide : MemStackOr booked u (withdrawFootprint b) := by
    apply b2Frame.weaken
    intro x hit
    rcases hit with data | rent | refund
    · rw [er] at data
      change inSpan (b.dataPtr 1) PvRecOff.size x at data
      have hit : inSpan (b.dataPtr 1 + 0) PvRecOff.size x := by simpa only [u64_add_0] using data
      exact dirty 1 (by simp) 0 PvRecOff.size (by
        rw [recSize]
        decide) hit
    · exact Or.inr (Or.inl (er ▸ rent))
    · exact Or.inr (Or.inr (eo ▸ refund))
  have falseWide {s v : SvmState} (f : MemStackOr s v (fun _ => False)) :
      MemStackOr s v (withdrawFootprint b) := f.weaken (fun _ impossible => impossible.elim)
  have frame : MemStackOr b.sPre u (withdrawFootprint b) :=
    (falseWide initialFrame).trans_same ((falseWide clockFrame).trans_same
      (queueWide.trans_same ((falseWide freshFrame').trans_same
        ((falseWide alignFrame').trans_same (b1Wide.trans_same b2Wide)))))
  have initialMem : initial.mem = b.sPre.mem := by
    rw [← initialEq]
    rfl
  have bookkeeping := withdraw_bookkeeping_execution b nd ev er eo inv poolOwner recOwner poolSize recSize
    wp wr vspan rspan recFull ownSpan dataDisj recOwnDisj vaultRecGeom vaultOwnGeom initialMem initialFrame
    oldMagic oldBinding vaultMagic clockFrame queueFrame freshFrame' alignFrame' b1Frame b2Frame frame
    queueTotal covered totalCovered totalWritten applyRun (by omega) (by omega)
  obtain ⟨ks, ledger⟩ := bookkeeping
  by_cases positive : payout > 0
  · have room : 1265 ≤ u.stackSp.toNat := by omega
    have hi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
    have pendingWide {w : SvmState}
        (f : MemStackOr clocked w (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8)) :
        MemStackOr b.sPre w (withdrawFootprint b) := by
      have wide : MemStackOr clocked w (withdrawFootprint b) := by
        apply f.weaken
        intro x hit
        rw [ev] at hit
        exact dirty 0 (by simp) PvOff.totalPendingShares 8 (by
          rw [poolSize]
          decide) hit
      exact (falseWide initialFrame).trans_same ((falseWide clockFrame).trans_same wide)
    have trailEq : 0 < nm → mk = b.slotPtr 11 := by
      intro pos
      obtain ⟨w, wFrame, step⟩ := cursor pos
      have headers := withdraw_suffix_headers b hCpi nd (pendingWide wFrame)
      have current := (headers 10 (by
        rw [TxSlotBundle.specs, txAccSpecs_length]
        omega) (by decide)).2
      rw [ep, current] at step
      exact (SvmStep.ok.inj step).1.symm
    obtain ⟨trailing, trails, trailLength, trailPath, trailSlots⟩ :=
      withdraw_trail_checked (hCpi := hCpi) b nd bindings frame fitCount trailEq room hi positive cpiRun
    have pflSize : (b.acct 5).data.size ≠ 165 := by
      obtain ⟨w, wFrame, size⟩ := pflLength
      have fields := ((withdraw_pre_cpi_facts b nd (pendingWide wFrame)).1 5).2
      have hdr : (w.readU64 (b.slotPtr 5 + ABI.accDataLenOffset)).toNat = (b.acct 5).data.size := fields
      rw [epfl] at size
      rw [size] at hdr
      intro bad
      rw [bad] at hdr
      exact (by decide : PflOff.size.toNat ≠ 165) hdr
    have handler0 : initial.cpiHandler = hCpi := by
      rw [← initialEq]
      rfl
    have linked0 : initial.linkedCalleeProgs = [] := by
      rw [← initialEq]
      rfl
    have handler : u.cpiHandler = hCpi := b2Cfg.1.trans (b1Cfg.1.trans (alignCfg.1.trans (clockCfg.1.trans handler0)))
    have unlinked : u.linkedCalleeProgs = [] :=
      b2Cfg.2.trans (b1Cfg.2.trans (alignCfg.2.trans (clockCfg.2.trans linked0)))
    exact withdraw_payment_preserves b nd bindings handler unlinked room hi trailing trailLength
      trailPath trailSlots (withdraw_original_lengths b nd frame) pflSize env ledger frame positive cpiRun
  · have zero : payout = 0 := UInt64.toNat_inj.mp (by
      have bound := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp positive)
      change payout.toNat ≤ 0 at bound
      change payout.toNat = 0
      omega)
    rw [zero] at cpiRun
    obtain rfl := vault_withdraw_zero_cpi_state cpiRun
    exact ⟨ks, ledger⟩
/-- A successful serialized withdrawal preserves the receipt ledger and exact dead shares. -/
theorem withdraw_handler_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi bounds) hCpi)
    (run : handleWithdrawVault ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead (commitTx c metas signers t) := by
  generalize initialEq : serializeTxWithCpi c metas signers ix progId hCpi = initial at run
  obtain ⟨a, entry, slot, clocked, clockRun, navRun⟩ := vault_withdraw_entry run
  have entryTx := entry
  rw [← initialEq] at entryTx
  obtain ⟨b, nd, bindings⟩ := withdraw_bundle bounds entryTx
  have fixed := bindings
  simp only [List.cons.injEq, and_true] at fixed
  obtain ⟨ev, er, eo, ed, ex, epfl, ea, em, edv, et, ep⟩ := fixed
  obtain ⟨count, poolOwner, recOwner, poolSize, recSize, wp, wr, vspan, rspan, recFull, ownSpan,
    dataDisj, recOwnDisj, vaultRecGeom, vaultOwnGeom, initialFrame, oldMagic, oldBinding, ixSpan, ixAbove⟩ :=
    withdraw_context b nd initialEq entry bindings
  obtain ⟨oldReceipt, oldShares, oldPending⟩ := withdraw_entry_receipt b nd recOwner recSize oldMagic oldBinding
  have room0 : 10000 ≤ initial.stackSp.toNat := by
    rw [← initialEq]
    change 10000 ≤ STACK_MEM_HI.toNat
    decide
  have hi0 : initial.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [← initialEq]
    exact Nat.le_refl _
  obtain ⟨clockFrame, clockStack, clockCfg⟩ := withdraw_clock_execution (by omega) hi0 clockRun
  change MemStackOr initial clocked (fun _ => False) at clockFrame
  have clockLow := clockStack.1
  have clockHi := clockStack.2
  obtain ⟨mk, ctx, cap, nav, nm, queuedState, valued, aligned, queueFrame, queueTotal, fresh,
    freshFrame, freshStack, alignFrame, alignStack, spot, b1Run, fitCount, cursor,
    pflLength, alignCfg, queueHi⟩ := withdraw_nav_execution vspan
      (by
        rw [count]
        exact b.hLen) (by
        rw [count]
        exact bounds.1) (by omega) (by omega) navRun
  have alignLo := alignStack.1
  have alignHi := alignStack.2
  have freshHi := freshStack.2
  have freshFrame' := freshFrame.to_memStackOr (Nat.le_trans queueHi (by omega))
  have alignFrame' := alignFrame.to_memStackOr (by omega)
  obtain ⟨payout, booked, b1Frame, b1Stack, covered, totalCovered, totalWritten, b2Run, b1Cfg⟩ :=
    withdraw_b1_execution_config vspan rspan dataDisj (by omega) (by omega) b1Run
  have b1Lo := b1Stack.1
  have b1Hi := b1Stack.2
  have dirty (i : Fin 11) (member : i ∈ ([0, 1] : List (Fin 11))) (off len : UInt64)
      (fit : off.toNat + len.toNat ≤ (b.acct i).data.size) {x : Ptr}
      (hit : inSpan (b.dataPtr i.val + off) len x) : withdrawFootprint b x :=
    Or.inl (in_dirtyData member (nd i) fit hit)
  have queueWide : MemStackOr clocked queuedState (withdrawFootprint b) := by
    apply queueFrame.weaken
    intro x hit
    rw [ev] at hit
    exact dirty 0 (by simp) PvOff.totalPendingShares 8 (by
      rw [poolSize]
      decide) hit
  have falseWide {s v : SvmState} (f : MemStackOr s v (fun _ => False)) :
      MemStackOr s v (withdrawFootprint b) := f.weaken (fun _ impossible => impossible.elim)
  have prefixFrame : MemStackOr b.sPre aligned (withdrawFootprint b) :=
    (falseWide initialFrame).trans_same ((falseWide clockFrame).trans_same
      (queueWide.trans_same ((falseWide freshFrame').trans_same (falseWide alignFrame'))))
  have clockWide : MemStackOr b.sPre clocked (withdrawFootprint b) :=
    (falseWide initialFrame).trans_same (falseWide clockFrame)
  have burnSame : clocked.readU64 (entry.slice.ptr + 1) = aligned.readU64 (entry.slice.ptr + 1) :=
    (withdraw_suffix_word b nd clockWide ixSpan ixAbove).trans
      (withdraw_suffix_word b nd prefixFrame ixSpan ixAbove).symm
  exact withdraw_tail_preserves bounds env inv b nd bindings poolOwner recOwner poolSize recSize wp wr vspan rspan
    recFull ownSpan dataDisj recOwnDisj vaultRecGeom vaultOwnGeom initialEq initialFrame oldMagic oldBinding
    entry.vaultMagic clockFrame clockCfg queueFrame freshFrame' alignFrame' alignCfg b1Frame b1Cfg (by omega)
    (by omega) (burnSame ▸ queueTotal) covered totalCovered totalWritten (by
      rw [count] at fitCount
      exact fitCount) cursor pflLength b2Run
/-- Rollback and successful commit both preserve the exact withdrawal dead-share contribution. -/
theorem vault_compiled_withdraw_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi bounds) hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 3) (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  apply vault_compiled_withdraw_preserves_of_success bounds nonempty opcode inv
  intro post run
  exact withdraw_handler_preserves bounds env run inv
/-- A receipt data word survives the Op 9 prefix, which writes only `vault.totalPendingShares` and the stack. -/
theorem settle_receipt_word {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs}
    {clocked queuedState valued aligned : SvmState} {off : UInt64}
    (vspan : SpanValid a.vault.dataPtr PvOff.size) (rspan : SpanValid a.receipt.dataPtr PvRecOff.size)
    (dataDisj : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size)
    (queueFrame : MemStackOr clocked queuedState (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8))
    (freshFrame : MemStackOr queuedState valued (fun _ => False))
    (alignFrame : MemStackOr valued aligned (fun _ => False))
    (fit : off.toNat + 8 ≤ PvRecOff.size.toNat) :
    aligned.readU64 (a.receipt.dataPtr + off) = clocked.readU64 (a.receipt.dataPtr + off) := by
  refine (alignFrame.readU64_outside rspan fit (fun _ _ w => w)).trans
    ((freshFrame.readU64_outside rspan fit (fun _ _ w => w)).trans
      (queueFrame.readU64_outside rspan fit (fun x hx hw => ?_)))
  have h1 := rspan.field_noWrap fit
  have h2 := vspan.field_noWrap (by decide : PvOff.totalPendingShares.toNat + 8 ≤ PvOff.size.toNat)
  unfold inSpan at hx hw
  unfold spansDisjoint at dataDisj
  rw [h1.1] at hx
  rw [h2.1] at hw
  change _ + off.toNat ≤ _ ∧ _ < _ + off.toNat + 8 at hx
  change _ + 296 ≤ _ ∧ _ < _ + 296 + 8 at hw
  change _ + 304 ≤ _ ∨ _ + 152 ≤ _ at dataDisj
  change off.toNat + 8 ≤ 152 at fit
  omega
end Percolator.Verify.AbstractShareLedgerVaultTrace
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultTrace."
