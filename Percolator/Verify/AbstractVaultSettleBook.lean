import Percolator.Verify.AbstractVaultSettleFrame
import Percolator.Verify.AbstractVaultDustSettleGuard
import LeanSVM.Verify.Hygiene

/-!
# Vault Op 9 pre-CPI bookkeeping on a serialized transaction (Issue #198)

`settle_staged` runs Op 9 (`SettleMaturedWithdrawVault`) from any initial state that carries the serialized
transaction memory, through the clock read and `stNav`, up to the pre-CPI state `u` at which Op 3's payment
run `hwCpi` takes over. `SettleStaged` collects every fact the chain-level theorems need, all stated against
the canonical eleven-slot bundle `b` and the serialized pre-state `b.sPre`:

* maturity, lockup and burn bounds of the queued request `pend = receipt.pendingWithdrawShares`,
* the exact payout `stPay cap pend totalShares exitCapPayout` with `cap` the live vault capital,
* the write footprint (`withdrawFootprint`), the unchanged first 240 bytes of the vault slot and the unchanged
  cooldown words, the exact `totalShares` burn, and the receipt effects (closed, or partial with bindings kept),
* configuration preservation (`PrivCfg`), stack room and the trailing-market cursor for the Core CPI.

The initial state is abstract (memory, stack pointer and slot only), so the same theorem serves the plain and
the linked-callee serializations.
-/

namespace Percolator.Verify.AbstractVaultSettleBook

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerVaultWithdrawCommit Percolator.Verify.AbstractVaultDeposit
open Percolator.Verify.AbstractSameSlotPoolVaultWdHelper Percolator.Verify.AbstractSameSlotPoolVaultWdPre
open Percolator.Verify.AbstractSameSlotPoolVaultWdBookHelper Percolator.Verify.AbstractVaultQueueCpiPriv
open Percolator.Verify.AbstractVaultQueueNiSteps Percolator.Verify.AbstractVaultQueueNiWithdrawAux
open Percolator.Verify.AbstractVaultQueueLiveWdFrame Percolator.Verify.AbstractVaultSettleFrame
open Percolator.Verify.AbstractVaultWithdrawExists (Accs hwCpi Plain)
open Percolator.Verify.AbstractVaultSettleStage Percolator.Verify.AbstractVaultSettleNav
open Percolator.Verify.AbstractVaultSettleBurn

/-- Pre-CPI facts of a successful Op 9 run. `initial` is the handler entry state, `u` the pre-CPI state and
    `t` the final state. See the module comment. -/
structure SettleStaged {progId : Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} (initial : SvmState) (a : Accs) (cap payout mk nm : UInt64) (u t : SvmState)
    (b : TxSlotBundle c metas signers ix progId 11) : Prop where
  frame : MemStackOr b.sPre u (withdrawFootprint b)
  cfg : PrivCfg initial u
  room : 1265 ≤ u.stackSp.toNat
  hi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat
  fitCount : 11 + nm.toNat ≤ metas.length
  trailEq : 0 < nm → mk = b.slotPtr 11
  pflLen : (b.acct 5).data.size = PflOff.size.toNat
  pflPin : b.key 5 = readPubkey b.sPre (b.dataPtr 0 + PvOff.vaultPortfolio)
  pendPos : 0 < (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat
  lockOk : (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.lastDepositSlot)).toNat +
    (b.sPre.readU64 (b.dataPtr 0 + PvOff.lockupSlots)).toNat ≤ c.slot.toNat
  unlockOk : b.sPre.readU64 (b.dataPtr 1 + PvRecOff.withdrawUnlockSlot) ≤ c.slot
  covered : b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) ≤
    b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)
  sharesLe : b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares) ≤ b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares)
  dead : DEAD_PV_SHARES ≤ b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares) -
    b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)
  capEq : cap.toNat = vaultNavNat b.sPre (b.slotPtr 5)
  payEq : payout = stPay cap (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares))
    (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares)) (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.exitCapPayout))
  slot0 : AccMemUnchanged b.sPre u (b.slotPtr 0) 240
  lockSame : u.readU64 (b.dataPtr 0 + PvOff.lockupSlots) = b.sPre.readU64 (b.dataPtr 0 + PvOff.lockupSlots)
  delaySame : u.readU64 (b.dataPtr 0 + PvOff.withdrawDelaySlots) =
    b.sPre.readU64 (b.dataPtr 0 + PvOff.withdrawDelaySlots)
  total : u.readU64 (b.dataPtr 0 + PvOff.totalShares) = b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares) -
    b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)
  pendTotal : (u.readU64 (b.dataPtr 0 + PvOff.totalPendingShares)).toNat =
    (b.sPre.readU64 (b.dataPtr 0 + PvOff.totalPendingShares)).toNat -
      (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat
  shares : (u.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat =
    (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat -
      (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat
  pending : (u.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat = 0
  closed : b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares) =
    b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) →
    u.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_CLOSED
  kept : b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares) ≠
    b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) →
    u.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC ∧
    readPubkey u (b.dataPtr 1 + PvRecOff.vault) = b.key 0 ∧
    readPubkey u (b.dataPtr 1 + PvRecOff.owner) = b.key 2
  cpiRun : hwCpi a payout mk nm u = .ok () t

/-- **Op 9 pre-CPI bookkeeping (Issue #198)**: see the module comment. -/
theorem settle_staged {progId : Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {a : Accs} {n slot : UInt64} {slice : LeanSVM.ByteSlice}
    {initial clocked t : SvmState} {b : TxSlotBundle c metas signers ix progId 11}
    (bounds : AgaveTxBounds c metas signers ix) (pb : WdPreBundle a n slice b 1)
    (hmem : initial.mem = b.sPre.mem) (hsp : initial.stackSp = STACK_MEM_HI) (hslot : initial.slot = c.slot)
    (hClk : PercolatorVault.getClockSlot initial = .ok slot clocked)
    (hNav : stNav a n slot clocked = .ok () t) :
    ∃ cap payout mk nm u, SettleStaged initial a cap payout mk nm u t b := by
  have hHi0 : initial.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hsp]
    exact Nat.le_refl _
  have hRm0 : 10000 ≤ initial.stackSp.toNat := by
    rw [hsp]
    decide
  obtain ⟨hSlEq, hClkFr, hClkSt, _⟩ := wd_clock_extra (by omega) hHi0 hClk
  have clkPriv := getClockSlot_priv (by omega) hClk
  have c1 := hClkSt.1
  have c2 := hClkSt.2
  obtain ⟨mk, ctx, cap, nav, nm, qSt, vSt, aligned, navPre, hQFr, hQTot, qPlain, qLo, qHi, navRun, hNavFr, vLo,
    vHi, spotRun, hSpotFr, hNavSt, hB1, hFitCnt, hCursor, hPflLen, _⟩ :=
    settle_nav_extra pb.vspan (by
      rw [pb.cntNat]
      exact b.hLen) (by
      rw [pb.cntNat]
      exact bounds.1) (by omega) (by omega) hNav
  have a1 := hNavSt.1
  have a2 := hNavSt.2
  have hF0' : MemStackOr b.sPre initial (fun _ => False) := fun x _ => congrFun hmem x
  have hPreClk : MemStackOr b.sPre clocked (fun _ => False) := hF0'.trans_same hClkFr
  have hQHi : qSt.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  have hVHi : vSt.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  obtain ⟨hRecAl, _⟩ := wd_rec_prefix_mem (sB := aligned) pb.vspan pb.rspan pb.disjVR hPreClk hQFr hNavFr hQHi
    hSpotFr hVHi (fun _ _ => rfl)
  have hAlR (off : UInt64) (hf : off.toNat + 8 ≤ PvRecOff.size.toNat) :
      aligned.readU64 (a.receipt.dataPtr + off) = b.sPre.readU64 (a.receipt.dataPtr + off) :=
    (hRecAl.readU64 pb.rspan hf).symm
  have hClR (off : UInt64) (hf : off.toNat + 8 ≤ PvRecOff.size.toNat) :
      clocked.readU64 (a.receipt.dataPtr + off) = b.sPre.readU64 (a.receipt.dataPtr + off) :=
    wd_u64_out hPreClk pb.rspan hf (fun _ _ h => h)
  have pendAl : aligned.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
      clocked.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) :=
    (hAlR _ (by decide)).trans (hClR _ (by decide)).symm
  obtain ⟨payout, booked, hB1Fr, hB1St, hCovAl, hShLeAl, hDeadAl, hTotW, hPay, hB2, b1Plain⟩ :=
    settle_b1_extra pb.vspan pb.rspan (by omega) (by omega) pendAl hB1
  have k1 := hB1St.1
  have k2 := hB1St.2
  obtain ⟨_, hRecBk⟩ := wd_rec_prefix_mem pb.vspan pb.rspan pb.disjVR hPreClk hQFr hNavFr hQHi hSpotFr hVHi hB1Fr
  have hRecBkSp : SpanValid a.receipt.dataPtr PvRecOff.cumShareSlots := pb.rspan.mono (by decide)
  have pendBk : booked.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
      b.sPre.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) :=
    (hRecBk.readU64 hRecBkSp (off := PvRecOff.pendingWithdrawShares) (by decide)).symm
  rw [hClR _ (by decide)] at hCovAl hDeadAl hTotW hPay hB2
  rw [hAlR PvRecOff.shares (by decide)] at hCovAl hShLeAl hB2
  rw [hAlR PvRecOff.exitCapPayout (by decide)] at hPay
  obtain ⟨u, hB2Fr, hB2St, hShU, hPdU, hClosed, hPart, b2Plain, hCpiRun⟩ :=
    settle_b2_extra pb.rFull pb.oSpan pb.disjRO (by omega) (by omega) hCovAl (by
      rw [pendBk]
      exact hCovAl) hB2
  have hAlFr0 : MemStackOr b.sPre aligned (inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8) := by
    have hQ' := hQFr
    rw [pb.ev] at hQ'
    exact (hPreClk.trans_union (hQ'.trans_union ((hNavFr.to_memStackOr hQHi).trans_same
      (hSpotFr.to_memStackOr hVHi)))).weaken (fun _ h => h.elim False.elim (fun g => g.elim id False.elim))
  obtain ⟨hFrame, hSlot0, hTotU⟩ := wd_slot0_240_and_tot pb hAlFr0 hB1Fr hB2Fr
  have hVaultField (off : UInt64) (hf : off.toNat + 8 ≤ PvOff.size.toNat)
      (hd1 : off.toNat + 8 ≤ PvOff.totalShares.toNat ∨ PvOff.totalShares.toNat + 8 ≤ off.toNat)
      (hd2 : off.toNat + 8 ≤ PvOff.totalPendingShares.toNat) :=
    wd_vault_u64_pres (p0 := a.vault) (p1 := a.receipt) (p2 := a.owner)
      pb.vspan pb.rspan pb.rFull pb.oSpan pb.disjVR
      (by
        rw [pb.ev, pb.er]
        exact FrameAuto.slots_disjoint pb.sp0 pb.sp1F (by decide) (pb.nd 0) (pb.nd 1))
      (by
        rw [pb.ev, pb.eo]
        exact FrameAuto.slots_disjoint pb.sp0 pb.sp2H (by decide) (pb.nd 0) (pb.nd 2))
      hPreClk hQFr hNavFr hQHi hSpotFr hVHi hB1Fr hB2Fr hf hd1 hd2
  have hPendTot : (u.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)).toNat =
      (b.sPre.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)).toNat -
        (b.sPre.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)).toNat := by
    have kept : u.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) =
        qSt.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) :=
      pend_total_kept (p0 := a.vault) (p1 := a.receipt) (p2 := a.owner) pb.vspan pb.rspan pb.rFull pb.oSpan
        pb.disjVR (by
          rw [pb.ev, pb.er]
          exact FrameAuto.slots_disjoint pb.sp0 pb.sp1F (by decide) (pb.nd 0) (pb.nd 1)) (by
          rw [pb.ev, pb.eo]
          exact FrameAuto.slots_disjoint pb.sp0 pb.sp2H (by decide) (pb.nd 0) (pb.nd 2))
        hNavFr hQHi hSpotFr hVHi hB1Fr hB2Fr
    rw [kept, hQTot, hClR _ (by decide), wd_u64_out hPreClk pb.vspan (by decide) (fun _ _ h => h)]
  rw [pb.ev, pb.er] at hPendTot
  have hLockPres := hVaultField PvOff.lockupSlots (by decide) (Or.inl (by decide)) (by decide)
  have hDelPres := hVaultField PvOff.withdrawDelaySlots (by decide) (Or.inr (by decide)) (by decide)
  have vSpan0 : SpanValid (b.dataPtr 0) PvOff.size :=
    slot_data_spanValid b pb.nd 0 (Nat.le_of_eq pb.poolSz.symm)
  have hTotAl : aligned.readU64 (b.dataPtr 0 + PvOff.totalShares) =
      b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares) :=
    hAlFr0.readU64_outside vSpan0 (by decide) (fun x hx hw => by
      have h1 := vSpan0.field_noWrap (by decide : PvOff.totalShares.toNat + 8 ≤ PvOff.size.toNat)
      have h2 := vSpan0.field_noWrap (by decide : PvOff.totalPendingShares.toNat + 8 ≤ PvOff.size.toNat)
      unfold inSpan at hx hw
      rw [h1.1] at hx
      rw [h2.1] at hw
      change _ + 152 ≤ _ ∧ _ < _ + 152 + 8 at hx
      change _ + 296 ≤ _ ∧ _ < _ + 296 + 8 at hw
      omega)
  have hFW {s1 s2 : SvmState} (f : MemStackOr s1 s2 (fun _ => False)) :
      MemStackOr s1 s2 (withdrawFootprint b) := f.weaken (fun _ h => h.elim)
  have hVaultW {s1 s2 : SvmState}
      (f : MemStackOr s1 s2 (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8)) :
      MemStackOr s1 s2 (withdrawFootprint b) :=
    f.weaken fun _ hx => by
      rw [pb.ev] at hx
      exact wd_dirty_mem (i := 0) b pb.nd (by decide) (by
        rw [pb.poolSz]
        decide) hx
  have hWide {w : SvmState} (f : MemStackOr clocked w (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8)) :
      MemStackOr b.sPre w (withdrawFootprint b) := (hFW hPreClk).trans_same (hVaultW f)
  have hPflSz : (b.acct 5).data.size = PflOff.size.toNat := by
    obtain ⟨w, hwFr, hSz⟩ := hPflLen
    have h5 := ((withdraw_pre_cpi_facts b pb.nd (hWide hwFr)).1 5).2
    change (w.readU64 (b.slotPtr 5 + ABI.accDataLenOffset)).toNat = (b.acct 5).data.size at h5
    rw [← pb.epfl, hSz] at h5
    exact h5.symm
  have hCap : cap.toNat = vaultNavNat b.sPre (b.slotPtr 5) := by
    have pflSpan : SpanValid a.vaultPfl.dataPtr PflOff.size :=
      pb.epfl ▸ slot_data_spanValid b pb.nd 5 (Nat.le_of_eq hPflSz.symm)
    rw [loadFreshPvNav_totCap qLo hQHi pflSpan navRun, pb.epfl]
    unfold vaultNavNat
    rw [pfl_word pb.nd (hWide hQFr) hPflSz (off := PflOff.capital) (by decide),
      pfl_word pb.nd (hWide hQFr) hPflSz (off := PflOff.totalLockedMm) (by decide)]
  have hPflPin : b.key 5 = readPubkey b.sPre (b.dataPtr 0 + PvOff.vaultPortfolio) := by
    have hKey := nav_pfl_key navRun
    rw [pb.epfl, pfl_key pb.nd (hWide hQFr), pb.ev] at hKey
    have hQ0 : MemStackOr b.sPre qSt (inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8) := by
      have hQ' := hQFr
      rw [pb.ev] at hQ'
      exact (hPreClk.trans_union hQ').weaken (fun _ h => h.elim False.elim id)
    have hv : readPubkey qSt (b.dataPtr 0 + PvOff.vaultPortfolio) =
        readPubkey b.sPre (b.dataPtr 0 + PvOff.vaultPortfolio) :=
      hQ0.readPubkey_outside vSpan0 (by decide) (fun x hx hw => ?_)
    · exact hKey.trans hv
    have h1 := vSpan0.field_noWrap (by decide : PvOff.vaultPortfolio.toNat + 32 ≤ PvOff.size.toNat)
    have h2 := vSpan0.field_noWrap (by decide : PvOff.totalPendingShares.toNat + 8 ≤ PvOff.size.toNat)
    unfold inSpan at hx hw
    rw [h1.1] at hx
    rw [h2.1] at hw
    change _ + 72 ≤ _ ∧ _ < _ + 72 + 32 at hx
    change _ + 296 ≤ _ ∧ _ < _ + 296 + 8 at hw
    omega
  rw [pb.er] at hCovAl hShLeAl hDeadAl hTotW hPay hShU hPdU hClosed hPart pendBk
  rw [pb.ev] at hShLeAl hDeadAl hTotW hPay
  change _ ≤ aligned.readU64 (b.dataPtr 0 + PvOff.totalShares) at hShLeAl
  change DEAD_PV_SHARES ≤ aligned.readU64 (b.dataPtr 0 + PvOff.totalShares) - _ at hDeadAl
  change booked.readU64 (b.dataPtr 0 + PvOff.totalShares) =
    aligned.readU64 (b.dataPtr 0 + PvOff.totalShares) - _ at hTotW
  change payout = stPay cap _ (aligned.readU64 (b.dataPtr 0 + PvOff.totalShares)) _ at hPay
  rw [hTotAl] at hShLeAl hDeadAl hTotW hPay
  have navPre' := navPre
  unfold SettleNavPre at navPre'
  have lockClk : clocked.readU64 (a.vault.dataPtr + PvOff.lockupSlots) =
      b.sPre.readU64 (a.vault.dataPtr + PvOff.lockupSlots) := hLockPres.1
  rw [hClR _ (by decide), hClR _ (by decide), hClR _ (by decide), lockClk, pb.er, pb.ev, hSlEq, hslot]
    at navPre'
  refine ⟨cap, payout, mk, nm, u, hFrame,
    (clkPriv.trans (priv_of_plain qPlain)).trans ((loadFreshPvNav_priv navRun).trans
      ((spotAligned_priv (by omega) spotRun).trans ((priv_of_plain b1Plain).trans (priv_of_plain b2Plain)))),
    by
      have := hB2St.1
      omega, by
      have := hB2St.2
      omega, by rwa [pb.cntNat] at hFitCnt, fun hpos => ?_, hPflSz, hPflPin, navPre'.2.1, navPre'.1, navPre'.2.2.1,
    hCovAl, hShLeAl, hDeadAl, hCap, hPay, hSlot0, ?_, ?_, hTotU.trans hTotW, hPendTot, hShU, ?_, hClosed,
    fun hne => ?_, hCpiRun⟩
  · obtain ⟨w, hwFr, hCur⟩ := hCursor hpos
    exact wd_trail_eq (hCpi := hCpi) bounds pb.nd (hWide hwFr) (by simpa only [pb.epr] using hCur)
  · have h := hLockPres.2.2
    rw [pb.ev] at h
    exact h
  · have h := hDelPres.2.2
    rw [pb.ev] at h
    exact h
  · exact hPdU.trans (by
      rw [pendBk]
      exact Nat.sub_self _)
  · obtain ⟨hm, hv, ho⟩ := hPart hne
    rw [← pb.er] at hm hv ho
    rw [(hRecBk.readU32 hRecBkSp (off := PvRecOff.magic) (by decide)).symm] at hm
    rw [(hRecBk.readPubkey hRecBkSp (off := PvRecOff.vault) (by decide)).symm] at hv
    rw [(hRecBk.readPubkey hRecBkSp (off := PvRecOff.owner) (by decide)).symm] at ho
    rw [pb.er] at hm hv ho
    exact ⟨hm.trans pb.oldMag, hv.trans pb.oldVault, ho.trans pb.oldOwner⟩

/-- The staged burn program of this development is the handler tail `settleTail` of the Op 9 accounting
    (Issue #194). -/
theorem stB1_eq_settleTail (a : Accs) (pend curSlot cap mk nm : UInt64) :
    stB1 a pend curSlot cap mk nm = AbstractVaultDustSettleGuard.settleTail a pend curSlot cap mk nm := by
  with_unfolding_all rfl

/-- The exact payout `stPay` of `SettleStaged.payEq` is the exact payout `settlePay` of the Op 9 accounting
    (Issue #194): the live pro-rata value capped by the request-time `exitCapPayout`. -/
theorem stPay_eq_settlePay (cap pend totSh exitCap : UInt64) :
    stPay cap pend totSh exitCap = AbstractVaultDustSettleGuard.settlePay cap pend totSh exitCap := rfl

end Percolator.Verify.AbstractVaultSettleBook

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSettleBook."
