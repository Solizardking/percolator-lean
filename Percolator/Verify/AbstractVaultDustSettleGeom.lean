import Percolator.Verify.AbstractVaultQueueCpiWdTrail
import Percolator.Verify.AbstractVaultQueueNiWithdrawAux

/-!
Issue #194 (`handleSettleMaturedWithdrawVault`, Op 9): geometry premises, readback frames and the run from the
pre-CPI state to the FINAL state, shared by `AbstractVaultDustSettleGuard` and `AbstractVaultDustSettleAccounting`.

* `SettleGeom`: the serialized-input premises every Op 9 readback is stated under (vault data, receipt account
  and `owner` header in account memory, non-wrapping, pairwise disjoint).
* `compiled_settle_paid`: every successful `hwCpi` run from the pre-CPI state `sPost` to the final state `t`
  ends in the `/ 5` exit gate on `t`, is the identity when `payout = 0`, and otherwise is a stack-only table
  setup followed by ONE `cpiVaultTransfer7` `WithdrawCollateral` call whose amount argument is `payout`.
* `SettlePaid.keeps`: the vault and receipt data bytes of `t` equal those of `sPost` when `payout = 0`, or when
  the Core CPI leaves them alone (`CoreCpiKeeps`, an explicit PREMISE: it is not derived here).
-/

open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep
open Percolator Percolator.PercolatorVault Percolator.Verify.AbstractVaultAmmRewards

namespace Percolator.Verify.AbstractVaultDustSettleGeom

/-- The eleven fixed accounts of Op 9 (same order and record as Op 3). -/
abbrev SettleAccs := AbstractVaultWithdrawExists.Accs

/-- Serialized-input geometry assumed by the Op 9 readbacks: the vault data, the receipt account and the
    `owner` header lie in account memory (above the stack), do not wrap, and are pairwise disjoint. -/
structure SettleGeom (a : SettleAccs) : Prop where
  vspan : SpanValid (dataPtr a.vault) PvOff.size
  rspan : SpanValid a.receipt 240
  ospan : SpanValid a.owner 88
  ro : spansDisjoint a.receipt 240 a.owner 88
  vr : spansDisjoint (dataPtr a.vault) PvOff.size a.receipt 240
  vo : spansDisjoint (dataPtr a.vault) PvOff.size a.owner 88

theorem SettleGeom.rdata {a : SettleAccs} (G : SettleGeom a) : SpanValid (dataPtr a.receipt) PvRecOff.size :=
  G.rspan.subspan (off := 88) (subSz := 152) (by decide)

theorem SettleGeom.rdataNat {a : SettleAccs} (G : SettleGeom a) :
    (dataPtr a.receipt).toNat = a.receipt.toNat + 88 :=
  (G.rspan.field_noWrap (off := 88) (w := 152) (by decide)).1

theorem SettleGeom.vrData {a : SettleAccs} (G : SettleGeom a) :
    spansDisjoint (dataPtr a.vault) PvOff.size (dataPtr a.receipt) PvRecOff.size := by
  have nat := G.rdataNat
  have vr := G.vr
  unfold spansDisjoint at vr ⊢
  change _ + 304 ≤ _ ∨ _ + 240 ≤ _ at vr
  change _ + 304 ≤ _ ∨ _ + 152 ≤ _
  omega

/-- A `u64` field of a valid span survives any step whose non-stack writes avoid its eight bytes. -/
theorem keepWord {s u : SvmState} {W : Ptr → Prop} {base sz off : UInt64}
    (fr : MemStackOr s u W) (hv : SpanValid base sz) (fit : off.toNat + 8 ≤ sz.toNat)
    (dis : ∀ x : Ptr, base.toNat + off.toNat ≤ x.toNat → x.toNat < base.toNat + off.toNat + 8 → ¬ W x) :
    u.readU64 (base + off) = s.readU64 (base + off) :=
  fr.readU64_outside hv fit fun x hx => by
    have nat := (hv.field_noWrap (w := 8) fit).1
    unfold inSpan at hx
    rw [nat] at hx
    exact dis x hx.1 hx.2

/-- A `u64` field of a valid span is unchanged when every byte of the span is. -/
theorem keepSpanWord {s u : SvmState} {base sz off : UInt64} (hv : SpanValid base sz)
    (fit : off.toNat + 8 ≤ sz.toNat) (eq : ∀ x, inSpan base sz x → u.mem x = s.mem x) :
    u.readU64 (base + off) = s.readU64 (base + off) := by
  have nat := hv.field_noWrap (w := 8) fit
  refine readU64_eq_of_mem_agree nat.2.1 fun x hx => eq x ?_
  unfold inSpanNat at hx
  unfold inSpan
  omega

/-- Non-stack footprint of the Op 9 head: the vault `totalPendingShares` word. -/
def PendFoot (a : SettleAccs) : Ptr → Prop := inSpan (dataPtr a.vault + PvOff.totalPendingShares) 8

/-- Non-stack footprint of the Op 9 tail before the Core CPI. -/
def SettleFoot (a : SettleAccs) (x : Ptr) : Prop :=
  inSpan (dataPtr a.vault + PvOff.totalShares) 8 x ∨ inSpan a.receipt 240 x ∨ inSpan a.owner 88 x

/-- Receipt data words survive a step that writes only the stack and `PendFoot`. -/
theorem SettleGeom.keepRec {a : SettleAccs} (G : SettleGeom a) {s u : SvmState} {off : UInt64}
    (fr : MemStackOr s u (PendFoot a)) (fit : off.toNat + 8 ≤ PvRecOff.size.toNat) :
    u.readU64 (dataPtr a.receipt + off) = s.readU64 (dataPtr a.receipt + off) :=
  keepWord fr G.rdata fit fun x lo up w => by
    have vr := G.vrData
    have nat := (G.vspan.field_noWrap (off := PvOff.totalPendingShares) (w := 8) (by decide)).1
    unfold PendFoot inSpan at w
    unfold spansDisjoint at vr
    rw [nat] at w
    change _ + 304 ≤ _ ∨ _ + 152 ≤ _ at vr
    change _ + 8 ≤ 152 at fit
    change (_ + 296 ≤ _ ∧ _ < _ + 296 + 8) at w
    omega

/-- The vault `totalShares` word survives a step that writes only the stack and `PendFoot`. -/
theorem SettleGeom.keepShares {a : SettleAccs} (G : SettleGeom a) {s u : SvmState}
    (fr : MemStackOr s u (PendFoot a)) :
    u.readU64 (dataPtr a.vault + PvOff.totalShares) = s.readU64 (dataPtr a.vault + PvOff.totalShares) :=
  keepWord fr G.vspan (by decide) fun x lo up w => by
    have nat := (G.vspan.field_noWrap (off := PvOff.totalPendingShares) (w := 8) (by decide)).1
    unfold PendFoot inSpan at w
    rw [nat] at w
    change _ + 152 ≤ _ at lo
    change _ < _ + 152 + 8 at up
    change (_ + 296 ≤ _ ∧ _ < _ + 296 + 8) at w
    omega

/-- The vault `totalPendingShares` word survives a step that writes only the stack and `SettleFoot`. -/
theorem SettleGeom.keepPending {a : SettleAccs} (G : SettleGeom a) {s u : SvmState}
    (fr : MemStackOr s u (SettleFoot a)) :
    u.readU64 (dataPtr a.vault + PvOff.totalPendingShares) =
      s.readU64 (dataPtr a.vault + PvOff.totalPendingShares) :=
  keepWord fr G.vspan (by decide) fun x lo up w => by
    have nat := (G.vspan.field_noWrap (off := PvOff.totalShares) (w := 8) (by decide)).1
    have vr := G.vr
    have vo := G.vo
    unfold SettleFoot inSpan at w
    unfold spansDisjoint at vr vo
    rw [nat] at w
    change _ + 304 ≤ _ ∨ _ + 240 ≤ _ at vr
    change _ + 304 ≤ _ ∨ _ + 88 ≤ _ at vo
    change _ + 296 ≤ _ at lo
    change _ < _ + 296 + 8 at up
    change (_ + 152 ≤ _ ∧ _ < _ + 152 + 8) ∨ (_ ∧ _ < _ + 240) ∨ (_ ∧ _ < _ + 88) at w
    omega

/-- The queue gate on a request settled in full (`burn` is the whole queued request): the payout is EXACTLY
    `min live receipt.exitCapPayout`, and only stack memory is written. -/
theorem exitCap_exact {rData : Ptr} {burn live slot payout : UInt64} {s t : SvmState}
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hb : s.readU64 (rData + PvRecOff.pendingWithdrawShares) = burn)
    (h : pvExitCapLimit rData burn live slot s = .ok payout t) :
    payout = (if live ≤ s.readU64 (rData + PvRecOff.exitCapPayout) then live
      else s.readU64 (rData + PvRecOff.exitCapPayout)) ∧
    MemStackOr s t (fun _ => False) ∧ MathSpecs.StackStep s t 8 := by
  unfold pvExitCapLimit at h
  svm_symexec h
  rw [hb] at hmulDiv_1 hmulDiv_2
  rw [Nat.mul_div_cancel_left _ hmulDiv_1] at hmulDiv_2
  rw [← UInt64.toNat_inj.mp hmulDiv_2]
  exact ⟨hret, hframe.to_memStackOr hi, hstack⟩

/-- `WithdrawVault`'s `/ 5` exit gate as enforced on the final state of Op 9 (zero-payout burns are exempt). -/
def SettleExitGate (f : Ptr) (payout : UInt64) (t : SvmState) : Prop :=
  payout = 0 ∨ t.readU64 (f + PflOff.totalIm) = 0 ∨
    t.readU64 (f + PflOff.totalIm) ≤
      (t.readU64 (f + PflOff.capital) + t.readU64 (f + PflOff.totalLockedMm)) / 5

/-- The exit gate is a pure check: it leaves the state unchanged and establishes `SettleExitGate`. -/
theorem compiled_settle_exit_gate {f : Ptr} {payout : UInt64} {sG t : SvmState}
    (h : pvRequireExitGate f payout sG = .ok () t) : t = sG ∧ SettleExitGate f payout t := by
  unfold pvRequireExitGate at h
  svm_symexec h
  subst hpost
  refine ⟨rfl, ?_⟩
  rcases hreq with (hz | hi) | hle
  · exact Or.inl hz
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr hle)

/-- The run from the pre-CPI state `sPost` to the FINAL state `t` of Op 9: the exit gate holds on `t`, a
    zero payout leaves `t = sPost`, and a positive payout is a stack-only seven-account table setup (`u`, at
    most 56 stack bytes, same CPI handler and caller privileges) followed by ONE Core `WithdrawCollateral`
    CPI whose amount argument is exactly `payout`. -/
def SettlePaid (a : SettleAccs) (payout : UInt64) (sPost t : SvmState) : Prop :=
  SettleExitGate (dataPtr a.vaultPfl) payout t ∧ (payout = 0 → t = sPost) ∧
  (0 < payout → ∃ (accs mktStart nMkts : UInt64) (bump : UInt8) (u : SvmState),
    MemStackOr sPost u (fun _ => False) ∧ MathSpecs.StackStep sPost u 56 ∧
    AbstractVaultQueueCpiPriv.PrivCfg sPost u ∧
    ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map (fun k => u.readU64 (accs + k)) =
      [a.dex, a.vaultPfl, a.vaultAuthPda, a.destTok, a.mint, a.dexVault, a.tokProg] ∧
    cpiVaultTransfer7 a.percProg accs IxOp.withdrawCollateral payout (keyPtr a.vault) bump 1 mktStart nMkts u =
      .ok () t)

/-- **Op 9 payment run (Issue #194)**: the compiled tail after the receipt update, read off as `SettlePaid`. -/
theorem compiled_settle_paid {a : SettleAccs} {payout mk nm : UInt64} {sPost t : SvmState}
    (room : 56 ≤ sPost.stackSp.toNat) (hi : sPost.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : AbstractVaultWithdrawExists.hwCpi a payout mk nm sPost = .ok () t) : SettlePaid a payout sPost t := by
  have gate : ∃ sG, pvRequireExitGate (dataPtr a.vaultPfl) payout sG = .ok () t := by
    have h' := h
    unfold AbstractVaultWithdrawExists.hwCpi AbstractVaultWithdrawExists.hwGate at h'
    split at h'
    · iterate 10 obtain ⟨_, _, _, h'⟩ := (bind_ok_iff ..).mp h'
      exact ⟨_, h'⟩
    · exact ⟨sPost, h'⟩
  obtain ⟨sG, hGate⟩ := gate
  refine ⟨(compiled_settle_exit_gate hGate).2, fun zero => ?_, fun pos => ?_⟩
  · subst zero
    unfold AbstractVaultWithdrawExists.hwCpi at h
    exact AbstractShareLedgerVaultWithdraw.vault_withdraw_exit_gate_state h
  · obtain ⟨accs, bump, u, fr, st, table, run, cfg⟩ := AbstractVaultQueueCpiWdTrail.wd_pos_payout_priv pos room hi h
    exact ⟨accs, mk, nm, bump, u, fr, st, cfg, table, run⟩

/-- PREMISE (not derived here): the Core `WithdrawCollateral` CPI of THIS run (started at a stack-only
    successor `u` of the pre-CPI state `sPost` holding the seven-account table of `SettlePaid`, ending in
    `t`) leaves the vault data and receipt data bytes as they were before the call. Neither account is
    passed to the CPI. -/
def CoreCpiKeeps (a : SettleAccs) (sPost t : SvmState) : Prop :=
  ∀ (accs payout mk nm : UInt64) (bump : UInt8) (u : SvmState), MemStackOr sPost u (fun _ => False) →
    ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map (fun k => u.readU64 (accs + k)) =
      [a.dex, a.vaultPfl, a.vaultAuthPda, a.destTok, a.mint, a.dexVault, a.tokProg] →
    cpiVaultTransfer7 a.percProg accs IxOp.withdrawCollateral payout (keyPtr a.vault) bump 1 mk nm u = .ok () t →
    ∀ x, inSpan (dataPtr a.vault) PvOff.size x ∨ inSpan (dataPtr a.receipt) PvRecOff.size x → t.mem x = u.mem x

/-- From the pre-CPI state to the final state the vault and receipt data bytes are unchanged, whenever the
    payout is zero (no CPI runs) or the Core CPI keeps them (`CoreCpiKeeps`). -/
theorem SettlePaid.keeps {a : SettleAccs} {payout : UInt64} {sPost t : SvmState}
    (paid : SettlePaid a payout sPost t) (G : SettleGeom a) (ok : payout = 0 ∨ CoreCpiKeeps a sPost t) :
    ∀ x, inSpan (dataPtr a.vault) PvOff.size x ∨ inSpan (dataPtr a.receipt) PvRecOff.size x →
      t.mem x = sPost.mem x := by
  intro x hx
  by_cases zero : payout = 0
  · rw [paid.2.1 zero]
  · have pos : 0 < payout := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun z => zero (UInt64.toNat_inj.mp z))
    obtain ⟨accs, mk, nm, bump, u, fr, _, _, table, run⟩ := paid.2.2 pos
    refine ((ok.resolve_left zero) accs payout mk nm bump u fr table run x hx).trans (fr x fun bad => ?_)
    have v1 := G.vspan.1
    have r1 := G.rdata.1
    unfold inSpan at hx
    rcases bad with lt | f
    · omega
    · exact f

end Percolator.Verify.AbstractVaultDustSettleGeom

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultDustSettleGeom."
