import Percolator.Verify.AbstractShareLedgerVaultTraceF
import Percolator.Verify.AbstractVaultLpWdAuthAux
import Percolator.Verify.AbstractAuthenticCoreReplayPrims
import LeanSVM.Verify.Hygiene

/-!
The trailing market accounts of the `PercolatorVault` Op 3 payment CPI, read from the run (Issue #176).

`trail_checked`: a successful `cpiVaultTransfer7 .. WithdrawCollateral` with `nm` trailing accounts starting
at serialized slot 11, from a state whose memory from slot 3 on is the entry memory, passes at most eight
trailing accounts, every one of them a non-duplicate slot (the loop's `requireNonDup`), and the cursor path
of the loop is exactly slots `11 .. 11 + nm`. It is the private
`AbstractShareLedgerVaultTrace.withdraw_transfer_checked` with the trail list made explicit.
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdrawTrailPath

open LeanSVM LeanSVM.Verify LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractAuthenticCoreReplayPrims Percolator.Verify.AbstractAuthenticCorePoolFrame
open Percolator.Verify.AbstractShareLedgerVaultTakeover Percolator.Verify.AbstractShareLedgerVaultWithdraw
open Percolator.Verify.AbstractVaultLpWdAuthAux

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

/-- Marker byte and cursor of every slot from 3 on, at a state that keeps the entry memory from slot 3. -/
theorem suffix_headers {pre u : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (valid : ValidSerializedInput pre ACC_MEM_LO specs ixLen) (hLen : 3 ≤ specs.length)
    (hFar : ∀ x : Ptr, (accPtr ACC_MEM_LO specs 3).toNat ≤ x.toNat → u.mem x = pre.mem x) :
    ∀ j, j < specs.length → 3 ≤ j →
      u.readU8 (accPtr ACC_MEM_LO specs j) = pre.readU8 (accPtr ACC_MEM_LO specs j) ∧
      AccountView.nextCursor (accPtr ACC_MEM_LO specs j) u = .ok (accPtr ACC_MEM_LO specs (j + 1)) u := by
  intro j hj lower
  have order : (accPtr ACC_MEM_LO specs 3).toNat ≤ (accPtr ACC_MEM_LO specs j).toNat := by
    rw [valid.accPtr_toNat (by omega), valid.accPtr_toNat (by omega)]
    have := accOffsetNat_mono (accs := specs) lower (Nat.le_of_lt hj)
    omega
  have suffix : ∀ x, (accPtr ACC_MEM_LO specs j).toNat ≤ x.toNat → u.mem x = pre.mem x :=
    fun x high => hFar x (Nat.le_trans order high)
  have byte : u.readU8 (accPtr ACC_MEM_LO specs j) = pre.readU8 (accPtr ACC_MEM_LO specs j) :=
    suffix _ (Nat.le_refl _)
  refine ⟨byte, ?_⟩
  have cursor := valid.nextCursor_at hj
  by_cases nondup : (specs[j]'hj).isDup = false
  · obtain ⟨h1, h2, h3, -, h5, h6⟩ := nonDup_slot_bounds valid hj nondup
    exact cursor_of_suffix suffix ⟨by omega, by omega⟩ cursor
  · have duplicate : (specs[j]'hj).isDup = true := by
      cases h : (specs[j]'hj).isDup with
      | false => exact False.elim (nondup h)
      | true => rfl
    have slot := valid.slotsValid j hj
    simp only [ValidAccSlot, duplicate, ite_true] at slot
    have marker : pre.readU8 (accPtr ACC_MEM_LO specs j) ≠ ABI.nonDupMarker := by
      rw [slot.1]
      exact slot.2
    simp only [AccountView.nextCursor, rawLoadU8, bind, SolanaM.bind, byte,
      beq_eq_false_iff_ne.mpr marker, Bool.false_eq_true, ite_false] at cursor ⊢
    exact congrArg (fun p => SvmStep.ok p u) (SvmStep.ok.inj cursor).1

theorem trail_checked {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {modId coreId : Pubkey} {hCpi : VerifyCpiHandler} {sP t : SvmState} {perc mk : AccountView}
    {accs amount vk nm : UInt64} {bump : UInt8}
    (bounds : AgaveTxBounds c metas sg ix) (fit : 11 + nm.toNat ≤ metas.length)
    (hFar : ∀ x : Ptr, (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 3).toNat ≤ x.toNat →
      sP.mem x = (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).mem x)
    (hMk : 0 < nm → mk = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 11)
    (room : 1209 ≤ sP.stackSp.toNat) (hi : sP.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64), AccWindow (sP.readU64 (accs + k)))
    (run : cpiVaultTransfer7 perc accs IxOp.withdrawCollateral amount vk bump 1 mk nm sP = .ok () t) :
    nm.toNat ≤ 8 ∧
    (∀ j, ∀ (_ : 11 ≤ j) (hj : j < 11 + nm.toNat),
      ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ (by omega))).isDup = false) ∧
    TakeoverTrailPath sP mk ((List.range' 11 nm.toNat).map (accPtr ACC_MEM_LO (txAccSpecs c metas sg))) := by
  have valid := serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix modId hCpi bounds
  have hSL : (txAccSpecs c metas sg).length = metas.length := txAccSpecs_length c metas sg
  have headers := suffix_headers valid (by omega) hFar
  obtain ⟨buf, s17, bound, bg, sc17, -, -, -, run⟩ := withdraw_transfer7_prefix room hi windows run
  have hNdT : ∀ j, ∀ (_ : 11 ≤ j) (hj : j < 11 + nm.toNat),
      ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ (by omega))).isDup = false := by
    by_cases positive : 0 < nm
    · simp only [positive, ite_true] at run
      obtain ⟨_, v, trailRun, run⟩ := (bind_ok_iff ..).mp run
      simp only [u64_add_assoc, UInt64.reduceAdd, hMk positive] at trailRun
      exact vault_trail_nondup (budget := 1208) (mOff := 152) (iOff := 672) (maxTrail := 8) (lowBound := 3)
        valid headers bg sc17 (by decide) (by decide) (by decide) 11 nm.toNat (by decide) (by simp) bound
        (by omega) trailRun
    · have zero : nm.toNat = 0 := by
        have b0 := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp positive)
        change nm.toNat ≤ 0 at b0
        omega
      intro j low high
      omega
  refine ⟨bound, hNdT, ?_⟩
  let full := mkCanonBundle (progId := modId) bounds (Nat.le_refl metas.length)
  have trailNd (j : Fin metas.length) (lo : 11 ≤ j.val) (high : j.val < 11 + nm.toNat) :
      full.nonDup j = true := by
    have nondup := hNdT j.val lo high
    simp only [full, mkCanonBundle, Bool.not_eq_true']
    exact nondup
  by_cases positive : 0 < nm
  · rw [hMk positive]
    refine trailPath_of_suffix (lo := (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 3).toNat)
      (takeover_bundle_trail_path full hCpi 11 nm.toNat fit trailNd) (fun x hx => hFar x hx) ?_
    intro v member
    obtain ⟨j, hjRange, rfl⟩ := List.mem_map.mp member
    have range := List.mem_range'.mp hjRange
    have hjS : j < (txAccSpecs c metas sg).length := by omega
    obtain ⟨h1, h2, h3, -, h5, h6⟩ := nonDup_slot_bounds valid hjS (hNdT j (by omega) (by omega))
    refine ⟨?_, by omega⟩
    change (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 3).toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat
    rw [valid.accPtr_toNat (by omega), valid.accPtr_toNat (by omega)]
    have := accOffsetNat_mono (accs := txAccSpecs c metas sg) (by omega : 3 ≤ j) (Nat.le_of_lt hjS)
    omega
  · have zero : nm.toNat = 0 := by
      have b0 := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp positive)
      change nm.toNat ≤ 0 at b0
      omega
    simp only [zero, List.range'_zero, List.map_nil]
    exact .nil _

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdrawTrailPath."
end Percolator.Verify.AbstractVaultLinkedWithdrawTrailPath
