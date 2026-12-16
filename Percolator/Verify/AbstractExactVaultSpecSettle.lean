import Percolator.Verify.AbstractExactVaultSpecSettleHead

/-! # Exact Vault Spec: `handleSettleMaturedWithdrawVault` (Op 9, Issue #171)

`handleSettleMaturedWithdrawVault_exact`: every successful compiled Op 9 run satisfies `SettleExact` under the
premises `SettlePre`. With `v`, `r` the vault and receipt records of the ENTRY state `s`:

* the pre-CPI state `sPost` (output of the handler's own `settleWrites` run) has vault record
  `settleVault v r.pendingWithdrawShares` and receipt record `settleReceipt r s.slot`, every field determined,
* the payout sent to Core is EXACTLY `settlePay cap r.pendingWithdrawShares v.totalShares r.exitCapPayout`,
  `cap` pinned by the handler's `loadFreshPvNav` run,
* the FINAL state `t` has the same two records under `PaidFrame`: the payout is `0`, or the payout CPI
  address geometry `PayGeom` holds (frame DERIVED by the kit theorem `settle_paid_records`), or the byte-frame
  premise `CoreCpiKeeps a sPost t` is assumed. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactVaultSpecSettle
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep
open Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractExactVaultSpecModel
open Percolator.Verify.AbstractVaultDustSettleGeom Percolator.Verify.AbstractVaultDustSettleGuard
open Percolator.Verify.AbstractVaultDustSettleAccounting
open Percolator.Verify.AbstractExactVaultSpecWithdrawCommit Percolator.Verify.AbstractExactVaultSpecWithdrawTail
open Percolator.Verify.AbstractExactVaultSpecSettleHead

/-- Vault record after Op 9: `totalShares` and `totalPendingShares` each burned by the settled request. -/
def settleVault (v : VaultRec) (pend : UInt64) : VaultRec :=
  { v with totalShares := v.totalShares - pend, totalPendingShares := v.totalPendingShares - pend }

/-- Receipt record after Op 9 at slot `slot`: accrual, then the burn of the whole queued request. -/
def settleReceipt (r : ReceiptRec) (slot : UInt64) : ReceiptRec :=
  applyRec (accrueRec r slot) (r.shares - r.pendingWithdrawShares) r.pendingWithdrawShares

theorem settleBurn_split (a : SettleAccs) (pend slot curSh totSh live : UInt64) :
    settleBurn a pend slot curSh totSh live = pvExitCapLimit (dataPtr a.receipt) pend live slot >>= fun p =>
      burnStage a slot pend curSh totSh >>= fun _ => pure p := by
  unfold settleBurn burnStage
  simp only [bind_assoc]

/-- `settleBurn` from `sA`, a stack-only step after `s0`, in record form. -/
theorem burn_after {a : SettleAccs} {pend slot curSh totSh live pay : UInt64} {s0 sA sPost : SvmState}
    (G : SettleGeom a) (fr0 : MemStackOr s0 sA (fun _ => False)) (st0 : MathSpecs.StackStep s0 sA 8)
    (room : 24 ≤ s0.stackSp.toNat) (hi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPend0 : s0.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = pend)
    (h : settleBurn a pend slot curSh totSh live sA = .ok pay sPost) :
    ReceiptRec.read sPost (dataPtr a.receipt) =
      applyRec (accrueRec (ReceiptRec.read s0 (dataPtr a.receipt)) slot) (curSh - pend) pend ∧
    Kept s0 sPost (dataPtr a.vault) PvOff.size [(152, 8)] ∧
    sPost.readU64 (dataPtr a.vault + PvOff.totalShares) = totSh - pend ∧
    MemStackOr s0 sPost (SettleFoot a) ∧ MathSpecs.StackStep s0 sPost 24 := by
  have a1 := st0.1
  have a2 := st0.2
  rw [settleBurn_split] at h
  obtain ⟨p, sB, hQ, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, sP, hB, hR⟩ := (bind_ok_iff ..).mp h
  cases hR
  obtain ⟨_, capF, stB⟩ := exitCap_exact (by omega) (by omega)
    ((keepWord fr0 G.rdata (by decide) (fun _ _ _ w => w)).trans hPend0) hQ
  have b1 := stB.1
  have b2 := stB.2
  exact burn_records G (fr0.trans_same capF) ⟨by omega, by omega⟩ room hi hB

/-- `settleWrites` from the spot-aligned state, in record form. -/
theorem writes_records {a : SettleAccs} {pend slot cap pay : UInt64} {aligned sPost : SvmState} (G : SettleGeom a)
    (room : 24 ≤ aligned.stackSp.toNat) (hi : aligned.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPend : aligned.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = pend)
    (h : settleWrites a pend slot cap aligned = .ok pay sPost) :
    ReceiptRec.read sPost (dataPtr a.receipt) =
      applyRec (accrueRec (ReceiptRec.read aligned (dataPtr a.receipt)) slot)
        (aligned.readU64 (dataPtr a.receipt + PvRecOff.shares) - pend) pend ∧
    Kept aligned sPost (dataPtr a.vault) PvOff.size [(152, 8)] ∧
    sPost.readU64 (dataPtr a.vault + PvOff.totalShares) =
      aligned.readU64 (dataPtr a.vault + PvOff.totalShares) - pend ∧
    MemStackOr aligned sPost (SettleFoot a) ∧ MathSpecs.StackStep aligned sPost 24 := by
  unfold settleWrites at h
  svm_symexec +split h
  · exact burn_after G (fun _ _ => rfl) (MathSpecs.StackStep.refl _ _) room hi hPend h
  · exact burn_after G (hframe.to_memStackOr hi) hstack room hi hPend h

/-- Exact record-level effect of a successful Op 9 run from entry `s` to final `t`. Every state is the output
    of a handler run equation (as in `SettleRun`). `v`, `r` are the ENTRY records. The records of the pre-CPI
    state `sPost` are the pure models, the payout is `settlePay`, and the final state has the same records
    under `PaidFrame` (zero payout, CPI address geometry, or the assumed byte frame). -/
def SettleExact (a : SettleAccs) (n : UInt64) (s t : SvmState) : Prop :=
  SettleMatured a s ∧ ∃ (sC : SvmState) (mk nm cap nav : UInt64) (navOut aligned sPost : SvmState),
    let v := VaultRec.read s (dataPtr a.vault)
    let r := ReceiptRec.read s (dataPtr a.receipt)
    let m := (settleQueued a sC).stackSp - 24
    let pay := settlePay cap r.pendingWithdrawShares v.totalShares r.exitCapPayout
    PercolatorVault.getClockSlot s = .ok s.slot sC ∧
    pvDepositMktCount (dataPtr a.vault) a.vaultPfl (n - 1) (settleQueued a sC) = .ok nm (settleQueued a sC) ∧
    (n > 11 → nextCursor a.percProg (settleQueued a sC) = .ok mk (settleQueued a sC)) ∧ (¬ n > 11 → mk = 0) ∧
    loadFreshPvNav (dataPtr a.vault) a.vaultPfl a.percProg m s.slot 0 (settleCtx a sC mk nm) = .ok (cap, nav) navOut ∧
    pvCheckDepositSpotAligned (dataPtr a.vault) a.vaultPfl a.percProg m true navOut = .ok () aligned ∧
    settleWrites a r.pendingWithdrawShares s.slot cap aligned = .ok pay sPost ∧
    AbstractVaultWithdrawExists.hwCpi a pay mk (if sC.readU64 (dataPtr a.vaultPfl + PflOff.totalIm) == 0 then n - 11
      else (settleCtx a sC mk nm).readU64 (m + 16)) sPost = .ok () t ∧
    VaultRec.read sPost (dataPtr a.vault) = settleVault v r.pendingWithdrawShares ∧
    ReceiptRec.read sPost (dataPtr a.receipt) = settleReceipt r s.slot ∧ Reached a s sPost ∧
    SettlePaid a pay sPost t ∧
    (PaidFrame a pay sPost t → VaultRec.read t (dataPtr a.vault) = settleVault v r.pendingWithdrawShares ∧
      ReceiptRec.read t (dataPtr a.receipt) = settleReceipt r s.slot)

/-- **Op 9 record spec from the run decomposition**: `SettleRun` (the existing compiled accounting theorem)
    plus the account-count guard `11 <= n` gives `SettleExact`. -/
theorem settle_exact {a : SettleAccs} {n : UInt64} {s t : SvmState} (P : SettlePre a n s) (n11 : 11 ≤ n.toNat)
    (run : SettleRun a n s t) : SettleExact a n s t := by
  obtain ⟨mat, sC, mk, nm, cap, nav, navOut, aligned, sPost, hClk, hCnt, m1, m0, hNav, hSpot, pay, led, paid⟩ := run
  obtain ⟨toAl, sp1, sp2⟩ := settle_head P n11 hClk hCnt hNav hSpot
  have G := P.geom
  have room := P.room
  have hi := P.hi
  have Kv := pend_vault G toAl
  have Kr := pend_receipt G toAl
  obtain ⟨_, _, _, hW, hC, _⟩ := id pay
  have aSh := Kr.readU64 (off := PvRecOff.shares) (by decide) (by decide)
  have aCap := Kr.readU64 (off := PvRecOff.exitCapPayout) (by decide) (by decide)
  have aPend := Kr.readU64 (off := PvRecOff.pendingWithdrawShares) (by decide) (by decide)
  have aTot := Kv.readU64 (off := PvOff.totalShares) (by decide) (by decide)
  obtain ⟨rec, Kb, tot, foot, stP⟩ := writes_records G (by omega) (by omega) aPend hW
  simp only [aTot, aCap] at hW hC
  have pendEq : sPost.readU64 (dataPtr a.vault + PvOff.totalPendingShares) =
      s.readU64 (dataPtr a.vault + PvOff.totalPendingShares) -
        s.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares) :=
    UInt64.toNat_inj.mp (by rw [led.2.2.1, u64_sub_toNat_noWrap mat.2.2.2.1])
  have vEq : VaultRec.read sPost (dataPtr a.vault) = settleVault (VaultRec.read s (dataPtr a.vault))
      (ReceiptRec.read s (dataPtr a.receipt)).pendingWithdrawShares := by
    rw [vault_two_words (Kv.trans Kb), tot, aTot, pendEq]
    rfl
  have rEq : ReceiptRec.read sPost (dataPtr a.receipt) = settleReceipt (ReceiptRec.read s (dataPtr a.receipt))
      s.slot := by
    rw [rec, ReceiptRec.read_same Kr, aSh]
    rfl
  refine ⟨mat, sC, mk, nm, cap, nav, navOut, aligned, sPost, hClk, hCnt, m1, m0, hNav, hSpot, hW, hC, vEq, rEq,
    Reached.of_head toAl sp1 sp2 foot stP, paid, fun keeps => ?_⟩
  obtain ⟨tv, tr⟩ := paid_records paid G keeps
  rw [tv, tr]
  exact ⟨vEq, rEq⟩

/-- **Exact spec of the compiled `handleSettleMaturedWithdrawVault` (Op 9)**: the eleven accounts are the
    handler's own cursor walk, and under `SettlePre` the run satisfies `SettleExact`. -/
theorem handleSettleMaturedWithdrawVault_exact {input : Ptr} {s t : SvmState}
    (h : handleSettleMaturedWithdrawVault input s = .ok () t) :
    ∃ (n : UInt64) (ix : LeanSVM.ByteSlice) (progId : Ptr) (a : SettleAccs),
      Input.parseIxOnly input s = .ok (n, a.vault, ix, progId) s ∧
      nextCursor a.vault s = .ok a.receipt s ∧ nextCursor a.receipt s = .ok a.owner s ∧
      nextCursor a.owner s = .ok a.destTok s ∧ nextCursor a.destTok s = .ok a.dex s ∧
      nextCursor a.dex s = .ok a.vaultPfl s ∧ nextCursor a.vaultPfl s = .ok a.vaultAuthPda s ∧
      nextCursor a.vaultAuthPda s = .ok a.mint s ∧ nextCursor a.mint s = .ok a.dexVault s ∧
      nextCursor a.dexVault s = .ok a.tokProg s ∧ nextCursor a.tokProg s = .ok a.percProg s ∧
      (SettlePre a n s → SettleExact a n s t) := by
  obtain ⟨n, ix, progId, a, hp, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, run⟩ := compiled_settle_matured_accounting h
  refine ⟨n, ix, progId, a, hp, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, fun P => settle_exact P ?_ (run P)⟩
  unfold handleSettleMaturedWithdrawVault at h
  obtain ⟨⟨n', vault', ix', progId'⟩, hp', h⟩ :=
    bind_pureM_ok (SvmPeel.PureOp.pureM (m := Input.parseIxOnly input)) h
  dsimp only at h
  obtain ⟨hreq, _⟩ := SvmPeel.bind_require_ok h
  cases hp.symm.trans hp'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hreq
  exact UInt64.le_iff_toNat_le.mp hreq.1

/-- The settled receipt holds exactly the unqueued shares. -/
theorem settleReceipt_shares (r : ReceiptRec) (slot : UInt64) :
    (settleReceipt r slot).shares = r.shares - r.pendingWithdrawShares := by
  unfold settleReceipt applyRec queueRec
  repeat' split
  all_goals first
    | rfl
    | exact Eq.symm ‹_›

/-- The settled receipt has no queued request left. -/
theorem settleReceipt_pending (r : ReceiptRec) (slot : UInt64) :
    (settleReceipt r slot).pendingWithdrawShares = 0 := by
  unfold settleReceipt applyRec queueRec
  repeat' split
  all_goals first
    | rfl
    | exact absurd (UInt64.le_refl _) ‹_›
    | exact UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos ‹_›)

/-- **Final-state records of Op 9**. `frame` asks for `PaidFrame` only at a pre-CPI state of THIS run: one
    `Reached` from `s` (so entry-state geometry transports to it) that satisfies `SettlePaid` towards `t`. -/
theorem SettleExact.final {a : SettleAccs} {n : UInt64} {s t : SvmState} (E : SettleExact a n s t)
    (frame : ∀ pay sPost, Reached a s sPost → SettlePaid a pay sPost t → PaidFrame a pay sPost t) :
    VaultRec.read t (dataPtr a.vault) = settleVault (VaultRec.read s (dataPtr a.vault))
      (ReceiptRec.read s (dataPtr a.receipt)).pendingWithdrawShares ∧
    ReceiptRec.read t (dataPtr a.receipt) = settleReceipt (ReceiptRec.read s (dataPtr a.receipt)) s.slot := by
  obtain ⟨_, _, _, _, _, _, _, _, sPost, _, _, _, _, _, _, _, _, _, _, reach, paid, fin⟩ := E
  exact fin (frame _ sPost reach paid)

/-- **Final-state records of Op 9 from address geometry alone**: no byte-frame premise, only the payout CPI
    geometry `PayGeom` at the reached pre-CPI state. -/
theorem SettleExact.final_geom {a : SettleAccs} {n : UInt64} {s t : SvmState} (E : SettleExact a n s t)
    (geo : ∀ pay sPost, Reached a s sPost → SettlePaid a pay sPost t → PayGeom a pay sPost t) :
    VaultRec.read t (dataPtr a.vault) = settleVault (VaultRec.read s (dataPtr a.vault))
      (ReceiptRec.read s (dataPtr a.receipt)).pendingWithdrawShares ∧
    ReceiptRec.read t (dataPtr a.receipt) = settleReceipt (ReceiptRec.read s (dataPtr a.receipt)) s.slot :=
  E.final fun pay sPost reach paid => Or.inr (Or.inl (geo pay sPost reach paid))

/-- **Consumer check**: the word-level ledger conclusion `SettleLedger a s t` of the existing Op 9 theory,
    re-derived on the FINAL state from the record spec alone. -/
theorem SettleExact.ledger {a : SettleAccs} {n : UInt64} {s t : SvmState} (E : SettleExact a n s t)
    (frame : ∀ pay sPost, Reached a s sPost → SettlePaid a pay sPost t → PaidFrame a pay sPost t) :
    SettleLedger a s t := by
  obtain ⟨tv, tr⟩ := E.final frame
  obtain ⟨_, _, _, hp, hs, hst, _⟩ := E.1
  have e1 := congrArg ReceiptRec.pendingWithdrawShares tr
  have e2 := congrArg ReceiptRec.shares tr
  have e3 := congrArg VaultRec.totalPendingShares tv
  have e4 := congrArg VaultRec.totalShares tv
  rw [settleReceipt_pending] at e1
  rw [settleReceipt_shares] at e2
  refine ⟨e1, ?_, ?_, ?_⟩
  · exact (congrArg UInt64.toNat e2).trans (u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp hs))
  · exact (congrArg UInt64.toNat e3).trans (u64_sub_toNat_noWrap hp)
  · exact (congrArg UInt64.toNat e4).trans
      (u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp (UInt64.le_trans hs hst)))

end Percolator.Verify.AbstractExactVaultSpecSettle

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactVaultSpecSettle."
