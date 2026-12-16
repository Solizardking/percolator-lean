import Percolator.Verify.AbstractShareLedgerVaultWithdrawFinalC
import Percolator.Verify.AbstractVaultSettleBurn
namespace Percolator.Verify.AbstractShareLedgerVaultTrace
open LeanSVM LeanSVM.Verify Percolator LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultTakeover Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open Percolator.Verify.AbstractShareLedgerVaultDeposit Percolator.Verify.AbstractShareLedgerVaultWithdraw
open Percolator.Verify.AbstractShareLedgerVaultWithdrawCommit Percolator.Verify.AbstractShareLedgerVaultWithdrawFinal
open LeanSVM.Verify.TxCommitFrame
/-- All writes before payment precede slot three, including both rent-transfer words. -/
theorem withdraw_suffix_frame {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {u : SvmState}
    (b : TxSlotBundle c metas signers ix progId 11)
    (nd : ∀ i, b.nonDup i = true) (frame : MemStackOr b.sPre u (withdrawFootprint b)) :
    ∀ x, (b.slotPtr 3).toNat ≤ x.toNat → u.mem x = b.sPre.mem x := by
  have valid := b.validInputWithCpi defaultCpiHandler
  have length : 11 ≤ b.specs.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using b.hLen
  have order (j : Fin 11) (low : j.val ≤ 3) :
      (b.slotPtr j.val).toNat ≤ (b.slotPtr 3).toNat := by
    change (accPtr ACC_MEM_LO b.specs j.val).toNat ≤ (accPtr ACC_MEM_LO b.specs 3).toNat
    rw [valid.accPtr_toNat (by omega), valid.accPtr_toNat (by omega)]
    have := accOffsetNat_mono (accs := b.specs) low (by omega : 3 ≤ b.specs.length)
    omega
  have before (j : Fin 11) (lt : j.val < 3) :
      (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + 10240 ≤ (b.slotPtr 3).toNat := by
    have disj := slotDisjoint (b := b) (i := j) (j := 3) (by
      intro same
      have := congrArg Fin.val same
      omega) (nd j) (nd 3)
    have ord := order j (by omega)
    unfold SlotDisjoint at disj
    change (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + 10240 ≤ (b.slotPtr 3).toNat ∨
      (b.slotPtr 3).toNat + 88 + (b.acct 3).data.size + 10240 ≤ (b.slotPtr j.val).toNat at disj
    omega
  intro x high
  apply frame x
  rintro (stack | data | rent | refund)
  · have info : ACC_MEM_LO.toNat ≤ (b.slotPtr 3).toNat := (b.slot_info (nd 3)).1
    have above : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    omega
  · obtain ⟨j, member, nj, hit⟩ := data
    have small : j.val < 3 := by
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with eq | eq
      all_goals omega
    have bound := before j small
    have info := b.slot_info (nd j)
    have dp : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
    change inSpanNat (b.dataPtr j.val) ((b.acct j).data.size + 10240) x at hit
    unfold inSpanNat at hit
    rw [dp] at hit
    omega
  · have bound : (b.slotPtr 1).toNat + 88 + (b.acct 1).data.size + 10240 ≤
        (b.slotPtr 3).toNat := before 1 (by decide)
    have info : (b.slotPtr 1).toNat + 88 + (b.acct 1).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (b.slot_info (nd 1)).2.1
    have addr : (b.slotPtr 1 + ABI.accLamportsOffset).toNat = (b.slotPtr 1).toNat + 72 :=
       u64_add_toNat_noWrap (a := b.slotPtr 1) (b := ABI.accLamportsOffset) (by
      change _ + 72 < 2 ^ 64
      omega)
    unfold inSpan at rent
    rw [addr] at rent
    change _ + 72 ≤ _ ∧ _ < _ + 72 + 8 at rent
    omega
  · have bound : (b.slotPtr 2).toNat + 88 + (b.acct 2).data.size + 10240 ≤
        (b.slotPtr 3).toNat := before 2 (by decide)
    have info : (b.slotPtr 2).toNat + 88 + (b.acct 2).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (b.slot_info (nd 2)).2.1
    have addr : (b.slotPtr 2 + ABI.accLamportsOffset).toNat = (b.slotPtr 2).toNat + 72 :=
      u64_add_toNat_noWrap (a := b.slotPtr 2) (b := ABI.accLamportsOffset) (by
      change _ + 72 < 2 ^ 64
      omega)
    unfold inSpan at refund
    rw [addr] at refund
    change _ + 72 ≤ _ ∧ _ < _ + 72 + 8 at refund
    omega
private theorem cursor_of_suffix {s v : SvmState} {cur next : Ptr}
    (frame : ∀ x, cur.toNat ≤ x.toNat → v.mem x = s.mem x) (window : AccWindow cur)
    (cursor : AccountView.nextCursor cur s = .ok next s) :
    AccountView.nextCursor cur v = .ok next v := by
  have byte : v.readU8 cur = s.readU8 cur := frame cur (Nat.le_refl _)
  have addr : (cur + ABI.accDataLenOffset).toNat = cur.toNat + 80 :=
    u64_add_ofNat_toNat_noWrap (by
      change cur.toNat + 80 < 2 ^ 64
      have := window.2
      omega)
  have word : v.readU64 (cur + ABI.accDataLenOffset) = s.readU64 (cur + ABI.accDataLenOffset) := by
    apply readU64_eq_of_memEqRange (by
      rw [addr]
      have := window.2
      omega)
    intro x hit
    apply frame x
    unfold inSpan at hit
    rw [addr] at hit
    omega
  simp only [AccountView.nextCursor, rawLoadU8, bind, SolanaM.bind, byte] at cursor ⊢
  split at cursor
  all_goals simp_all [rawLoadU64, SolanaM.bind]
private theorem withdraw_trail_nondup {specs : List SerializedAccSpec} {ixLen : UInt64}
    {pre s v w : SvmState} {buf : Ptr} {i count : UInt64} (valid : ValidSerializedInput pre ACC_MEM_LO specs ixLen)
    (headers : ∀ j, j < specs.length → 3 ≤ j →
      s.readU8 (accPtr ACC_MEM_LO specs j) = pre.readU8 (accPtr ACC_MEM_LO specs j) ∧
      AccountView.nextCursor (accPtr ACC_MEM_LO specs j) s = .ok (accPtr ACC_MEM_LO specs (j + 1)) s)
    (bg : CpiScratchBudget s 1208 buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (start remaining : Nat) (lower : 3 ≤ start) (length : i.toNat + remaining = count.toNat)
    (bound : count.toNat ≤ 8) (fit : start + remaining ≤ specs.length)
    (run : appendTrailReadonlyLoop (accPtr ACC_MEM_LO specs start) (buf + 152) (buf + 672) i count v = .ok () w) :
    ∀ j, ∀ (_ : start ≤ j) (_ : j < start + remaining), (specs[j]'(by omega)).isDup = false :=
  vault_trail_nondup (budget := 1208) (mOff := 152) (iOff := 672) (maxTrail := 8)
    (lowBound := 3) valid headers bg sc (by decide) (by decide) (by decide)
    start remaining lower length bound fit run
private theorem withdraw_transfer_checked {specs : List SerializedAccSpec} {ixLen : UInt64} {pre : SvmState}
    {perc trail : AccountView} {accs amount vk count : Ptr} {bump : UInt8} {s t : SvmState}
    (valid : ValidSerializedInput pre ACC_MEM_LO specs ixLen) (headers : ∀ j, j < specs.length → 3 ≤ j →
      s.readU8 (accPtr ACC_MEM_LO specs j) = pre.readU8 (accPtr ACC_MEM_LO specs j) ∧
      AccountView.nextCursor (accPtr ACC_MEM_LO specs j) s = .ok (accPtr ACC_MEM_LO specs (j + 1)) s)
    (fit : 11 + count.toNat ≤ specs.length) (trailEq : 0 < count → trail = accPtr ACC_MEM_LO specs 11)
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64), AccWindow (s.readU64 (accs + k)))
    (run : cpiVaultTransfer7 perc accs IxOp.withdrawCollateral amount vk bump 1 trail count s = .ok () t) :
    count.toNat ≤ 8 ∧ ∀ j, ∀ (_ : 11 ≤ j) (_ : j < 11 + count.toNat), (specs[j]'(by omega)).isDup = false := by
  obtain ⟨buf, s17, bound, bg, sc17, _, _, _, run⟩ := withdraw_transfer7_prefix room hi windows run
  refine ⟨bound, ?_⟩
  by_cases positive : 0 < count
  · simp only [positive, ite_true] at run
    obtain ⟨_, v, trailRun, run⟩ := (bind_ok_iff ..).mp run
    simp only [u64_add_assoc, UInt64.reduceAdd, trailEq positive] at trailRun
    exact withdraw_trail_nondup valid headers bg sc17 11 count.toNat (by decide)
      (by simp) bound fit trailRun
  · have zero : count.toNat = 0 := by
      have bound := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp positive)
      change count.toNat ≤ 0 at bound
      omega
    intro j low high
    omega
/-- The serialized suffix retains both cursor inputs, even when a slot is a duplicate. -/
theorem withdraw_suffix_headers {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {u : SvmState}
    (b : TxSlotBundle c metas signers ix progId 11) (hCpi : VerifyCpiHandler)
    (nd : ∀ i, b.nonDup i = true) (frame : MemStackOr b.sPre u (withdrawFootprint b)) :
    ∀ j, j < b.specs.length → 3 ≤ j → u.readU8 (b.slotPtr j) = (b.sPreCpi hCpi).readU8 (b.slotPtr j) ∧
      AccountView.nextCursor (b.slotPtr j) u = .ok (b.slotPtr (j + 1)) u := by
  intro j hj lower
  have valid := b.validInputWithCpi hCpi
  have length : 11 ≤ b.specs.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using b.hLen
  have order : (b.slotPtr 3).toNat ≤ (b.slotPtr j).toNat := by
    change (accPtr ACC_MEM_LO b.specs 3).toNat ≤ (accPtr ACC_MEM_LO b.specs j).toNat
    rw [valid.accPtr_toNat (by omega), valid.accPtr_toNat (by omega)]
    have := accOffsetNat_mono (accs := b.specs) lower (Nat.le_of_lt hj)
    omega
  have suffix : ∀ x, (b.slotPtr j).toNat ≤ x.toNat → u.mem x = (b.sPreCpi hCpi).mem x := by
    intro x high
    exact withdraw_suffix_frame b nd frame x (Nat.le_trans order high)
  have byte : u.readU8 (b.slotPtr j) = (b.sPreCpi hCpi).readU8 (b.slotPtr j) := suffix _ (Nat.le_refl _)
  refine ⟨byte, ?_⟩
  have cursor := valid.nextCursor_at hj
  change AccountView.nextCursor (b.slotPtr j) (b.sPreCpi hCpi) =
    .ok (b.slotPtr (j + 1)) (b.sPreCpi hCpi) at cursor
  by_cases nondup : b.specs[j].isDup = false
  · let L := originalSlotLayoutOfValid valid
    let i : OriginalSlotIndex b.specs := ⟨⟨j, hj⟩, nondup⟩
    have window : AccWindow (b.slotPtr j) := by
      refine ⟨L.above i, ?_⟩
      have fits : (b.slotPtr j).toNat + 88 + L.origLen i + 10240 < 2 ^ 64 := L.fits i
      omega
    exact cursor_of_suffix suffix window cursor
  · have duplicate : b.specs[j].isDup = true := by
      cases h : b.specs[j].isDup with
      | false => exact False.elim (nondup h)
      | true => rfl
    have slot := valid.slotsValid j hj
    simp only [ValidAccSlot, duplicate, ite_true] at slot
    have marker : (b.sPreCpi hCpi).readU8 (b.slotPtr j) ≠ ABI.nonDupMarker := by
      change (b.sPreCpi hCpi).readU8 (accPtr ACC_MEM_LO b.specs j) ≠ _
      rw [slot.1]
      exact slot.2
    simp only [AccountView.nextCursor, rawLoadU8, bind, SolanaM.bind, byte,
      beq_eq_false_iff_ne.mpr marker, Bool.false_eq_true, ite_false] at cursor ⊢
    exact congrArg (fun p => SvmStep.ok p u) (SvmStep.ok.inj cursor).1
private theorem trail_path_of_suffix {pre u : SvmState} {cur : AccountView} {trails : List AccountView}
    (path : TakeoverTrailPath pre cur trails) (agree : ∀ a ∈ trails, ∀ x, a.toNat ≤ x.toNat → u.mem x = pre.mem x) :
    TakeoverTrailPath u cur trails := by
  induction path with
  | nil cur => exact .nil cur
  | last cur window => exact .last cur window
  | @step cur next rest window cursor tail ih =>
    refine .step window (cursor_of_suffix (agree cur (by simp)) window cursor) ?_
    exact ih (fun a member => agree a (List.mem_cons_of_mem cur member))
/-- Successful withdrawal payment checks the complete original trailing-account path. -/
theorem withdraw_trail_checked {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs} {payout mk nm : UInt64} {u t : SvmState}
    (b : TxSlotBundle c metas signers ix progId 11) (nd : ∀ i, b.nonDup i = true)
    (bindings : [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
      a.mint, a.dexVault, a.tokProg, a.percProg] =
      [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10]) (frame : MemStackOr b.sPre u (withdrawFootprint b))
    (fit : 11 + nm.toNat ≤ metas.length) (trailEq : 0 < nm → mk = b.slotPtr 11)
    (room : 1265 ≤ u.stackSp.toNat) (hi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat) (positive : payout > 0)
    (run : Percolator.Verify.AbstractVaultWithdrawExists.hwCpi a payout mk nm u = .ok () t) :
    nm.toNat ≤ 8 ∧ ∃ trails : List AccountView, trails.length = nm.toNat ∧ TakeoverTrailPath u mk trails ∧
      ∀ a ∈ trails, ∃ i, a = (txSlotLayout c metas signers ix progId hCpi b.hB).slotPtr i := by
  let L := txSlotLayout c metas signers ix progId hCpi b.hB
  obtain ⟨accs, bump, staged, prep, stack, pointers, transfer, _, _⟩ :=
    withdraw_pos_payout_execution positive (by omega) hi run
  have stagedFrame : MemStackOr b.sPre staged (withdrawFootprint b) :=
    frame.trans_same (MemStackOr.weaken (fun _ impossible => impossible.elim) prep)
  have headers := withdraw_suffix_headers b hCpi nd stagedFrame
  have low := stack.1
  have high := stack.2
  have windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      AccWindow (staged.readU64 (accs + k)) := by
    intro k member
    have hit : staged.readU64 (accs + k) ∈
        ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map
          (fun off => staged.readU64 (accs + off)) := List.mem_map.mpr ⟨k, member, rfl⟩
    rw [pointers] at hit
    simp only [List.cons.injEq, and_true] at bindings
    obtain ⟨_, _, _, dest, dex, pfl, auth, mint, dv, tok, _⟩ := bindings
    have win (i : Fin 11) : AccWindow (b.slotPtr i.val) := by
      have info := b.slot_info (nd i)
      refine ⟨Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) info.1, ?_⟩
      have := info.2.1
      omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with eq | eq | eq | eq | eq | eq | eq
    · rw [eq, dex]
      exact win 4
    · rw [eq, pfl]
      exact win 5
    · rw [eq, auth]
      exact win 6
    · rw [eq, dest]
      exact win 3
    · rw [eq, mint]
      exact win 7
    · rw [eq, dv]
      exact win 8
    · rw [eq, tok]
      exact win 9
  have checked := withdraw_transfer_checked (b.validInputWithCpi hCpi) headers
    (by simpa only [TxSlotBundle.specs, txAccSpecs_length] using fit) trailEq (by omega) (by omega) windows transfer
  let full := mkCanonBundle (progId := progId) b.hB (Nat.le_refl metas.length)
  have trailNd (j : Fin metas.length) (lo : 11 ≤ j.val) (high : j.val < 11 + nm.toNat) :
      full.nonDup j = true := by
    have nondup := checked.2 j.val lo high
    simp only [full, mkCanonBundle, Bool.not_eq_true']
    exact nondup
  let trails := (List.range' 11 nm.toNat).map full.slotPtr
  refine ⟨checked.1, trails, ?_, ?_, ?_⟩
  · simp only [trails, List.length_map, List.length_range']
  · by_cases positive : 0 < nm
    · rw [trailEq positive]
      apply trail_path_of_suffix (takeover_bundle_trail_path full hCpi 11 nm.toNat fit trailNd)
      intro av member x above
      obtain ⟨j, hjRange, rfl⟩ := List.mem_map.mp member
      have range := List.mem_range'.mp hjRange
      have jlo : 3 ≤ j := by omega
      have jhi : j < b.specs.length := by
        rw [TxSlotBundle.specs, txAccSpecs_length]
        omega
      have valid := b.validInputWithCpi hCpi
      have order : (b.slotPtr 3).toNat ≤ (full.slotPtr j).toNat := by
        change (accPtr ACC_MEM_LO b.specs 3).toNat ≤ (accPtr ACC_MEM_LO b.specs j).toNat
        rw [valid.accPtr_toNat (by omega), valid.accPtr_toNat (by omega)]
        have := accOffsetNat_mono (accs := b.specs) jlo (Nat.le_of_lt jhi)
        omega
      exact withdraw_suffix_frame b nd frame x (Nat.le_trans order above)
    · have zero : nm.toNat = 0 := by
        have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp positive)
        change nm.toNat ≤ 0 at this
        omega
      simp only [trails, zero, List.range'_zero, List.map_nil]
      exact .nil _
  · exact takeover_bundle_trail_slots full hCpi 11 nm.toNat fit trailNd
end Percolator.Verify.AbstractShareLedgerVaultTrace
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultTrace."
