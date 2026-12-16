import Percolator.Verify.AbstractVaultDustSettleGeom

/-!
Issue #194 (`handleSettleMaturedWithdrawVault`, Op 9): universal safety of the PERMISSIONLESS settlement of a
matured queued withdrawal, read off every successful compiled run.

* `compiled_settle_pays_request_owner`: the payout token account is an initialized SPL account whose `owner`
  field is `receipt.owner` and whose `mint` is the pinned `dex.quoteMint`. The `owner` account is the receipt
  owner's wallet and `dex` is the vault's pinned Dex. No signature is consulted anywhere in the handler.
* `compiled_settle_payout`: under the geometry premises `SettleGeom`, the payout side of Op 9 (`settleTail`,
  started at the spot-aligned state with the whole request `pend` queued) satisfies `SettlePayout`. The NAMED
  pre-CPI state `sPost` is the output of the run equation `settleWrites ... aligned = .ok payout sPost`, the
  payout is EXACTLY `settlePay` (`min` of the live pro-rata NAV `settleLive` and `receipt.exitCapPayout`, an
  equality, not a bound), and the final state `t` is the output of `hwCpi a payout .. sPost = .ok () t`.
  Derived on `sPost` (`SettleWrote`): `receipt.pendingWithdrawShares = 0`, `receipt.shares = old - pend`,
  `vault.totalShares = old - pend`, and only the stack and `SettleFoot` were written.
* `settlePay_le`: the exact payout is at most the live pro-rata NAV and at most `receipt.exitCapPayout`.
Maturity, the `totalPendingShares` decrement and the final-state readbacks are in
`AbstractVaultDustSettleAccounting`.
-/

open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep
open Percolator Percolator.PercolatorVault Percolator.Verify.AbstractVaultAmmRewards
open Percolator.Verify.AbstractVaultDustSettleGeom

namespace Percolator.Verify.AbstractVaultDustSettleGuard

/-- The four leading accounts of Op 9 after `vault`: `receipt`, `owner`, `destTok`, `dex`. -/
def SettleAccounts (input : Ptr) (s : SvmState) (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) (receipt owner destTok dex : AccountView) : Prop :=
  Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧
  nextCursor vault s = .ok receipt s ∧ nextCursor receipt s = .ok owner s ∧
  nextCursor owner s = .ok destTok s ∧ nextCursor destTok s = .ok dex s

/-- Payout destination pin of Op 9: paid strictly to the request owner in the vault's collateral mint. -/
def SettlePaysOwner (s : SvmState) (vault receipt owner destTok dex : AccountView) : Prop :=
  readPubkey s (dataPtr destTok + 32) = readPubkey s (dataPtr receipt + PvRecOff.owner) ∧
  readPubkey s (dataPtr destTok) = readPubkey s (dataPtr dex + DexOff.quoteMint) ∧
  s.readU8 (dataPtr destTok + 108) = 1 ∧
  readPubkey s (dataPtr receipt + PvRecOff.owner) = readPubkey s (keyPtr owner) ∧
  readPubkey s (dataPtr receipt + PvRecOff.vault) = readPubkey s (keyPtr vault) ∧
  readPubkey s (keyPtr dex) = readPubkey s (dataPtr vault + PvOff.dex)

/-- **Op 9 pays strictly the request owner (Issue #194)**: every successful permissionless settle has
    `destTok.owner = receipt.owner`, `destTok.mint = dex.quoteMint` on the vault's pinned `dex`, an
    initialized `destTok`, and the `owner` account equal to the receipt owner (rent refund target). -/
theorem compiled_settle_pays_request_owner {input : Ptr} {s t : SvmState}
    (h : handleSettleMaturedWithdrawVault input s = .ok () t) :
    ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (receipt owner destTok dex : AccountView),
      SettleAccounts input s n vault ix progId receipt owner destTok dex ∧
      SettlePaysOwner s vault receipt owner destTok dex := by
  unfold handleSettleMaturedWithdrawVault at h
  svm_symexec h using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg, checkSplTokenOwnerPtr]
  exact ⟨n, vault, ix, progId, receipt, owner, destTok, dex, ⟨hparse, hcursor, hcursor_1, hcursor_2, hcursor_3⟩,
    hreq_29, hreq_30, hreq_28, hreq_25, hreq_24, hreq_20⟩

/-- Op 9 after the spot check, as the handler runs it: burn bounds, live pro-rata payout, queue gate, accrual,
    share burn, receipt update, optional Core CPI and exit gate. -/
def settleTail (a : SettleAccs) (pend curSlot cap mktStart nMkts : UInt64) : SolanaM Unit := do
  let curSh ← loadU64 (dataPtr a.receipt) PvRecOff.shares
  let totSh ← loadU64 (dataPtr a.vault) PvOff.totalShares
  SolanaM.require (pend <= curSh && curSh <= totSh && totSh - pend >= DEAD_PV_SHARES) PErr.insufficientFunds
  let livePayout ← if cap == 0 then pure 0 else LeanSVM.Math.mulDiv64 pend cap totSh
  let payout ← pvExitCapLimit (dataPtr a.receipt) pend livePayout curSlot
  accruePvReceipt (dataPtr a.receipt) curSlot
  storeU64 (dataPtr a.vault) PvOff.totalShares (totSh - pend)
  pvApplyWithdrawReceipt a.receipt a.owner (curSh - pend) pend
  if payout > 0 then
    let accs7 ← stackAlloc 56
    storeU64 accs7 0  a.dex
    storeU64 accs7 8  a.vaultPfl
    storeU64 accs7 16 a.vaultAuthPda
    storeU64 accs7 24 a.destTok
    storeU64 accs7 32 a.mint
    storeU64 accs7 40 a.dexVault
    storeU64 accs7 48 a.tokProg
    let bump ← loadU8 (dataPtr a.vault) PvOff.pdaBump
    cpiVaultTransfer7 a.percProg accs7 IxOp.withdrawCollateral payout (keyPtr a.vault) bump 1 mktStart nMkts
  pvRequireExitGate (dataPtr a.vaultPfl) payout

/-- The writes of Op 9 from the queue gate up to the Core CPI, returning the payout: queue gate, accrual,
    `totalShares` burn and receipt update. -/
def settleBurn (a : SettleAccs) (pend curSlot curSh totSh livePayout : UInt64) : SolanaM UInt64 := do
  let payout ← pvExitCapLimit (dataPtr a.receipt) pend livePayout curSlot
  accruePvReceipt (dataPtr a.receipt) curSlot
  storeU64 (dataPtr a.vault) PvOff.totalShares (totSh - pend)
  pvApplyWithdrawReceipt a.receipt a.owner (curSh - pend) pend
  return payout

/-- Everything Op 9 runs between the spot check and the Core CPI, returning the payout. -/
def settleWrites (a : SettleAccs) (pend curSlot cap : UInt64) : SolanaM UInt64 := do
  let curSh ← loadU64 (dataPtr a.receipt) PvRecOff.shares
  let totSh ← loadU64 (dataPtr a.vault) PvOff.totalShares
  SolanaM.require (pend <= curSh && curSh <= totSh && totSh - pend >= DEAD_PV_SHARES) PErr.insufficientFunds
  let livePayout ← if cap == 0 then pure 0 else LeanSVM.Math.mulDiv64 pend cap totSh
  settleBurn a pend curSlot curSh totSh livePayout

private theorem ite_bind {α β : Type} (c : Prop) [Decidable c] (x y : SolanaM α) (f : α → SolanaM β) :
    (if c then x else y) >>= f = if c then x >>= f else y >>= f := by
  split
  · rfl
  · rfl

/-- The handler tail is exactly `settleWrites` followed by Op 3's payment run `hwCpi` on the returned payout. -/
theorem settleTail_eq (a : SettleAccs) (pend curSlot cap mk nm : UInt64) :
    settleTail a pend curSlot cap mk nm =
      settleWrites a pend curSlot cap >>= fun payout => AbstractVaultWithdrawExists.hwCpi a payout mk nm := by
  unfold settleTail settleWrites settleBurn AbstractVaultWithdrawExists.hwCpi AbstractVaultWithdrawExists.hwGate
  simp only [bind_assoc, pure_bind, ite_bind]

/-- Live pro-rata payout of `pend` shares: `floor(pend * cap / totSh)` as a `u64`, `0` on a zero-capital vault. -/
def settleLive (cap pend totSh : UInt64) : UInt64 :=
  if cap = 0 then 0 else UInt64.ofNat (pend.toNat * cap.toNat / totSh.toNat)

/-- The EXACT payout of Op 9: the live pro-rata payout capped by the request-time `exitCapPayout`. -/
def settlePay (cap pend totSh exitCap : UInt64) : UInt64 :=
  if settleLive cap pend totSh ≤ exitCap then settleLive cap pend totSh else exitCap

/-- The exact payout never exceeds the live pro-rata NAV nor the request-time exit cap. -/
theorem settlePay_le (cap pend totSh exitCap : UInt64) :
    (settlePay cap pend totSh exitCap).toNat ≤ pend.toNat * cap.toNat / totSh.toNat ∧
    (settlePay cap pend totSh exitCap).toNat ≤ exitCap.toNat := by
  have live : (settleLive cap pend totSh).toNat ≤ pend.toNat * cap.toNat / totSh.toNat := by
    unfold settleLive
    split
    · exact Nat.zero_le _
    · rw [UInt64.toNat_ofNat']
      exact Nat.mod_le _ _
  unfold settlePay
  split
  · exact ⟨live, UInt64.le_iff_toNat_le.mp ‹_›⟩
  · exact ⟨Nat.le_trans (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp ‹_›))) live, Nat.le_refl _⟩

/-- Effects of the Op 9 writes from `s0` to the pre-CPI state `sPost`: only stack memory and `SettleFoot`
    changed, the receipt request is cleared, and the receipt and vault share words are burned by `pend`. -/
def SettleWrote (a : SettleAccs) (pend curSh totSh : UInt64) (s0 sPost : SvmState) : Prop :=
  MemStackOr s0 sPost (SettleFoot a) ∧ MathSpecs.StackStep s0 sPost 24 ∧
  sPost.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
  (sPost.readU64 (dataPtr a.receipt + PvRecOff.shares)).toNat = curSh.toNat - pend.toNat ∧
  sPost.readU64 (dataPtr a.vault + PvOff.totalShares) = totSh - pend

/-- **Op 9 burn stage (Issue #194)**: a successful `settleBurn` run started at `sA` (a stack-only step after
    `s0`, whose queued request is exactly `pend`) returns EXACTLY `min live exitCapPayout` and has the
    effects `SettleWrote`. -/
theorem compiled_settle_burn {a : SettleAccs} {pend curSlot curSh totSh live pay : UInt64} {s0 sA sPost : SvmState}
    (G : SettleGeom a) (fr0 : MemStackOr s0 sA (fun _ => False)) (st0 : MathSpecs.StackStep s0 sA 8)
    (room : 24 ≤ s0.stackSp.toNat) (hi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPend0 : s0.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = pend) (cov : pend ≤ curSh)
    (h : settleBurn a pend curSlot curSh totSh live sA = .ok pay sPost) :
    pay = (if live ≤ s0.readU64 (dataPtr a.receipt + PvRecOff.exitCapPayout) then live
      else s0.readU64 (dataPtr a.receipt + PvRecOff.exitCapPayout)) ∧ SettleWrote a pend curSh totSh s0 sPost := by
  have rdata := G.rdata
  have vspan := G.vspan
  have vr := G.vrData
  have hPend := (keepWord fr0 rdata (by decide) (fun _ _ _ w => w)).trans hPend0
  have hiA : sA.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans st0.2 hi
  have roomA := st0.1
  unfold settleBurn at h
  obtain ⟨payout, sB, hQ, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨exact, capF, stB⟩ := exitCap_exact (by omega) hiA hPend hQ
  svm_symexec h using [accruePvReceipt]
  obtain ⟨_, sP, hApp, hRet⟩ := (bind_ok_iff ..).mp h
  cases hRet
  have stA := hstack
  have roomB : 8 ≤ sB₃.stackSp.toNat := by
    have := stB.1
    have := stA.1
    omega
  have hiB : sB₃.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := stB.2
    have := stA.2
    omega
  have pendPre : sB₃.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = pend :=
    (by svm_pres_close : _ = sB.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).trans
      ((keepWord capF rdata (by decide) (fun _ _ _ w => w)).trans hPend)
  have eff := AbstractShareLedgerVaultWithdraw.vault_receipt_burn_effect G.rspan G.ospan G.ro roomB hiB cov
    (pendPre ▸ cov) hApp
  have appF := AbstractVaultQueueNiWithdrawAux.applyWithdraw_frame G.rspan G.ospan G.ro roomB hiB hApp
  have appS := (AbstractVaultWithdrawExists.app_pl _ _ _ _ _ _ _ roomB hApp).2
  have midF : MemStackOr sB sB₃ (fun x => inSpan (dataPtr a.vault + PvOff.totalShares) 8 x ∨
      inSpan (dataPtr a.receipt + PvRecOff.cumShareSlots) 16 x) := by svm_frame_close
  have vo := G.vo
  have vr' := G.vr
  have nat := G.rdataNat
  have r2 := G.rspan.2
  unfold spansDisjoint at vo vr'
  change _ + 304 ≤ _ ∨ _ + 240 ≤ _ at vr'
  change _ + 304 ≤ _ ∨ _ + 88 ≤ _ at vo
  refine ⟨?_, ?_, ?_, ?_, eff.1, ?_⟩
  · rw [keepWord fr0 rdata (by decide) (fun _ _ _ w => w)] at exact
    exact exact
  · refine (((fr0.trans_same capF).weaken (fun _ f => f.elim)).trans_same
      (midF.weaken fun x w => ?_)).trans_same (appF.weaken fun x w => Or.inr w)
    refine w.elim Or.inl fun c => Or.inr (Or.inl ?_)
    unfold inSpan at c ⊢
    rw [(rdata.field_noWrap (w := 16) (by decide)).1, nat] at c
    change _ + 88 + 136 ≤ _ ∧ _ < _ + 88 + 136 + 16 at c
    change _ ∧ _ < _ + 240
    omega
  · exact ⟨by
      have := stB.1
      have := stA.1
      have := appS.1
      omega, by
      have := st0.2
      have := stB.2
      have := stA.2
      have := appS.2
      omega⟩
  · apply UInt64.toNat_inj.mp
    rw [eff.2.1, pendPre]
    simp
  · exact (keepWord appF vspan (by decide) (fun x lo up w => by
      unfold inSpan at w
      change _ + 152 ≤ _ at lo
      change _ < _ + 152 + 8 at up
      change (_ ∧ _ < _ + 240) ∨ (_ ∧ _ < _ + 88) at w
      omega)).trans (by svm_pres_close)

/-- Payout side of Op 9 from the spot-aligned state `aligned` to the final state `t`, through the NAMED
    pre-CPI state `sPost`. The burn bounds are read at `aligned`. `sPost` is the output of the handler's own
    `settleWrites` run on `aligned`, whose returned payout is EXACTLY `settlePay` of the `aligned` words. `t` is
    the output of the payment run `hwCpi` (optional Core CPI of exactly that payout, then the exit gate) on
    `sPost`. `SettleWrote` lists the derived effects on `sPost`. -/
def SettlePayout (a : SettleAccs) (curSlot cap pend mktStart nMkts : UInt64) (aligned sPost t : SvmState) : Prop :=
  let curSh := aligned.readU64 (dataPtr a.receipt + PvRecOff.shares)
  let totSh := aligned.readU64 (dataPtr a.vault + PvOff.totalShares)
  let pay := settlePay cap pend totSh (aligned.readU64 (dataPtr a.receipt + PvRecOff.exitCapPayout))
  pend ≤ curSh ∧ curSh ≤ totSh ∧ DEAD_PV_SHARES ≤ totSh - pend ∧
  settleWrites a pend curSlot cap aligned = .ok pay sPost ∧
  AbstractVaultWithdrawExists.hwCpi a pay mktStart nMkts sPost = .ok () t ∧ SettleWrote a pend curSh totSh aligned sPost

/-- **Op 9 payout (Issue #194)**: under `SettleGeom`, a successful settle tail started at `aligned` with the
    whole request `pend` queued satisfies `SettlePayout` for a pre-CPI state `sPost`: it burns exactly `pend`,
    pays EXACTLY `settlePay`, and every state up to the final state `t` is the output of a run equation. -/
theorem compiled_settle_payout {a : SettleAccs} {pend curSlot cap mk nm : UInt64} {aligned t : SvmState}
    (G : SettleGeom a) (room : 24 ≤ aligned.stackSp.toNat) (hi : aligned.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPend : aligned.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = pend)
    (h : settleTail a pend curSlot cap mk nm aligned = .ok () t) :
    ∃ sPost, SettlePayout a curSlot cap pend mk nm aligned sPost t := by
  rw [settleTail_eq] at h
  obtain ⟨pay, sPost, hW, hC⟩ := (bind_ok_iff ..).mp h
  have hW' := hW
  unfold settleWrites at hW'
  svm_symexec +split hW'
  · have live : settleLive cap pend (aligned.readU64 (dataPtr a.vault + PvOff.totalShares)) = 0 := by
      simp only [settleLive, hc, ↓reduceIte]
    obtain ⟨ePay, wrote⟩ :=
      compiled_settle_burn G (fun _ _ => rfl) (MathSpecs.StackStep.refl _ _) room hi hPend hreq.1.1 hW'
    rw [← live] at ePay
    subst ePay
    exact ⟨sPost, hreq.1.1, hreq.1.2, hreq.2, hW, hC, wrote⟩
  · have live : settleLive cap pend (aligned.readU64 (dataPtr a.vault + PvOff.totalShares)) = livePayout := by
      simp only [settleLive, hc, ↓reduceIte]
      rw [← hmulDiv_2]
      exact UInt64.ofNat_toNat
    obtain ⟨ePay, wrote⟩ := compiled_settle_burn G (hframe.to_memStackOr hi) hstack room hi hPend hreq.1.1 hW'
    rw [← live] at ePay
    subst ePay
    exact ⟨sPost, hreq.1.1, hreq.1.2, hreq.2, hW, hC, wrote⟩

end Percolator.Verify.AbstractVaultDustSettleGuard

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultDustSettleGuard."
