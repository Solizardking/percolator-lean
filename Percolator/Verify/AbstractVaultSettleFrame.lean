import Percolator.Verify.AbstractVaultQueueLiveWdFrame
import Percolator.Verify.AbstractSameSlotPoolVaultWdBookHelper
import Percolator.Verify.AbstractVaultQueueCpiPriv
import Percolator.Verify.AbstractVaultQueueNiSteps
import LeanSVM.Verify.Hygiene

/-!
# Frame and key readbacks around the vault withdrawal footprint (Issue #198)

Small facts shared by the Op 9 chain-level proofs. A step confined to `withdrawFootprint` (vault data,
receipt data, and the receipt and owner lamports) leaves the vault portfolio slot 5 untouched (`pfl_word`,
`pfl_key`) and writes only below slot 3 (`footprint_below_slot3`). `nav_pfl_key` reads the portfolio key
check of `loadFreshPvNav`, and `priv_of_plain` turns a memory-and-stack-only step into `PrivCfg`.
-/

namespace Percolator.Verify.AbstractVaultSettleFrame

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerVaultWithdrawCommit Percolator.Verify.AbstractVaultQueueCpiPriv
open Percolator.Verify.AbstractVaultQueueNiWithdrawAux Percolator.Verify.AbstractSameSlotPoolVaultWdBookHelper
open Percolator.Verify.AbstractVaultWithdrawExists (Plain)

/-- A memory-and-stack-only step keeps the CPI handler, the caller privileges and the linked callees. -/
theorem priv_of_plain {s t : SvmState} (h : Plain s t) : PrivCfg s t := by
  obtain ⟨_, _, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩

/-- `loadFreshPvNav` checks that the portfolio account key is the vault's pinned `vaultPortfolio`. -/
theorem nav_pfl_key {vData mCtx slot : UInt64} {pfl perc : AccountView} {mode : UInt8} {q : UInt64 × UInt64}
    {s t : SvmState} (run : loadFreshPvNav vData pfl perc mCtx slot mode s = .ok q t) :
    accKey s pfl = readPubkey s (vData + PvOff.vaultPortfolio) := by
  unfold loadFreshPvNav at run
  svm_symexec run 10
  exact hreq

/-- A portfolio word of slot 5 survives any step confined to `withdrawFootprint`. -/
theorem pfl_word {progId : Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {b : TxSlotBundle c metas signers ix progId 11} {w : SvmState} {off : UInt64}
    (nd : ∀ i, b.nonDup i = true) (fr : MemStackOr b.sPre w (withdrawFootprint b))
    (sz : (b.acct 5).data.size = PflOff.size.toNat) (fit : off.toNat + 8 ≤ PflOff.size.toNat) :
    w.readU64 (AccountView.dataPtr (b.slotPtr 5) + off) =
      b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 5) + off) := by
  have hSuf := Percolator.Verify.AbstractShareLedgerVaultTrace.withdraw_suffix_frame b nd fr
  have hGe35 : (b.slotPtr 3).toNat ≤ (b.slotPtr 5).toNat := slot_ge_three b (j := 5) (by decide)
  have hHi5 : (b.slotPtr 5).toNat + 88 + (b.acct 5).data.size + 10240 < 2 ^ 64 := (b.slot_info (nd 5)).2.1
  have hDP5 : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 := dataPtr_toNat_of_lt (a := b.slotPtr 5) (by omega)
  have hPflSz : PflOff.size.toNat = 976 := rfl
  have hAdd := u64_add_toNat_noWrap (a := b.dataPtr 5) (b := off) (by omega)
  exact readU64_eq_of_memEqRange (by
    change (b.dataPtr 5 + off).toNat + 8 ≤ 2 ^ 64
    omega) (fun x hx => by
    unfold inSpan at hx
    change (b.dataPtr 5 + off).toNat ≤ x.toNat ∧ _ at hx
    rw [hAdd] at hx
    exact hSuf x (by omega))

/-- The key of slot 5 survives any step confined to `withdrawFootprint`. -/
theorem pfl_key {progId : Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {b : TxSlotBundle c metas signers ix progId 11} {w : SvmState}
    (nd : ∀ i, b.nonDup i = true) (fr : MemStackOr b.sPre w (withdrawFootprint b)) :
    accKey w (b.slotPtr 5) = b.key 5 := by
  have hSuf := Percolator.Verify.AbstractShareLedgerVaultTrace.withdraw_suffix_frame b nd fr
  have hGe35 : (b.slotPtr 3).toNat ≤ (b.slotPtr 5).toNat := slot_ge_three b (j := 5) (by decide)
  have hHi5 : (b.slotPtr 5).toNat + 88 + (b.acct 5).data.size + 10240 < 2 ^ 64 := (b.slot_info (nd 5)).2.1
  have hK5Add : (AccountView.keyPtr (b.slotPtr 5)).toNat = (b.slotPtr 5).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (by
      change (b.slotPtr 5).toNat + 8 < 2 ^ 64
      omega)
  exact (readPubkey_eq_of_memEqRange (by omega) (fun x hx => hSuf x (by
    unfold inSpan at hx
    rw [hK5Add] at hx
    omega))).trans (b.slot_info (nd 5)).2.2.2.1

/-- A step confined to `withdrawFootprint` writes only below slot 3. -/
theorem footprint_below_slot3 {progId : Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {b : TxSlotBundle c metas signers ix progId 11} {w : SvmState}
    (nd : ∀ i, b.nonDup i = true) (fr : MemStackOr b.sPre w (withdrawFootprint b)) :
    MemStackOr b.sPre w (BelowSlot3 b) := fun x outside =>
  Percolator.Verify.AbstractShareLedgerVaultTrace.withdraw_suffix_frame b nd fr x
    (Nat.le_of_not_lt (fun below => outside (Or.inr below)))

/-- The vault `totalPendingShares` word written by the queue decrement (state `q`) survives the NAV load,
    the spot check, the share burn and the receipt update up to the pre-CPI state `u`. -/
theorem pend_total_kept {q v al bk u : SvmState} {p0 p1 p2 : Ptr}
    (vspan : SpanValid (p0 + 88) PvOff.size) (rspan : SpanValid (p1 + 88) PvRecOff.size)
    (rFull : SpanValid p1 240) (oSpan : SpanValid p2 88)
    (disjVR : spansDisjoint (p0 + 88) PvOff.size (p1 + 88) PvRecOff.size)
    (disjV1 : spansDisjoint (p0 + 88) PvOff.size p1 240)
    (disjV2 : spansDisjoint (p0 + 88) PvOff.size p2 88)
    (hNavFr : SymExec.SymFrame (fun _ => False) q v) (hQHi : q.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSpotFr : SymExec.SymFrame (fun _ => False) v al) (hVHi : v.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hB1Fr : MemStackOr al bk (fun x => inSpan (p0 + 88 + PvOff.totalShares) 8 x ∨
      inSpan (p1 + 88 + PvRecOff.cumShareSlots) 16 x))
    (hB2Fr : MemStackOr bk u (fun x => inSpan (p1 + 88) PvRecOff.size x ∨
      inSpan (p1 + ABI.accLamportsOffset) 8 x ∨ inSpan (p2 + ABI.accLamportsOffset) 8 x)) :
    u.readU64 (p0 + 88 + PvOff.totalPendingShares) = q.readU64 (p0 + 88 + PvOff.totalPendingShares) := by
  have hf : PvOff.totalPendingShares.toNat + 8 ≤ PvOff.size.toNat := by decide
  have h2 : al.readU64 (p0 + 88 + PvOff.totalPendingShares) = q.readU64 (p0 + 88 + PvOff.totalPendingShares) :=
    (hSpotFr.accMemUnchanged (Nat.le_trans hVHi vspan.1) (fun _ _ h => h) |>.readU64 vspan hf).symm.trans
      (hNavFr.accMemUnchanged (Nat.le_trans hQHi vspan.1) (fun _ _ h => h) |>.readU64 vspan hf).symm
  refine (wd_u64_out hB2Fr vspan hf (fun x hx hw => ?_)).trans
    ((wd_u64_out hB1Fr vspan hf (fun x hx hw => ?_)).trans h2)
  · rcases hw with hw1 | hw2 | hw3
    · exact not_inSpan_of_spansDisjoint disjVR hw1 (vspan.inSpan_sub hf hx)
    · exact not_inSpan_of_spansDisjoint disjV1 (rFull.inSpan_sub (by decide) hw2) (vspan.inSpan_sub hf hx)
    · exact not_inSpan_of_spansDisjoint disjV2 (oSpan.inSpan_sub (by decide) hw3) (vspan.inSpan_sub hf hx)
  · rcases hw with hw0 | hw1
    · have ha := vspan.field_noWrap hf
      have hb := vspan.field_noWrap (by decide : PvOff.totalShares.toNat + (8 : UInt64).toNat ≤ PvOff.size.toNat)
      unfold inSpan at hx hw0
      rw [ha.1] at hx
      rw [hb.1] at hw0
      change _ + 296 ≤ _ ∧ _ < _ + 296 + 8 at hx
      change _ + 152 ≤ _ ∧ _ < _ + 152 + 8 at hw0
      omega
    · exact not_inSpan_of_spansDisjoint disjVR (rspan.inSpan_sub (by decide) hw1) (vspan.inSpan_sub hf hx)

end Percolator.Verify.AbstractVaultSettleFrame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSettleFrame."
