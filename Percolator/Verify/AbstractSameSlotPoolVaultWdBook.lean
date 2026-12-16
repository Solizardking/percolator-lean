import Percolator.Verify.AbstractSameSlotPoolVaultWdBookHelper

/-!
Bookkeeping stage (`initial → u`) for `PercolatorVault` Op 3 (`WithdrawVault`)
in Issue #138: proves the pre-CPI footprint, pool timing preservation, and
lockup/delay/receipt field readbacks on `u`.
-/

namespace Percolator.Verify.AbstractSameSlotPoolVaultWdBook

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultWithdraw
open Percolator.Verify.AbstractShareLedgerVaultWithdrawCommit
open Percolator.Verify.AbstractSameSlotPoolTypes Percolator.Verify.AbstractSameSlotPoolVaultPres
open Percolator.Verify.AbstractSameSlotPoolVaultDepCfg Percolator.Verify.AbstractSameSlotPoolVaultWdHelper
open Percolator.Verify.AbstractSameSlotPoolVaultWdSteps Percolator.Verify.AbstractSameSlotPoolVaultWdPre
open Percolator.Verify.AbstractSameSlotPoolVaultWdBookHelper

structure WdStaged (p : Pool) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler)
    (a : Percolator.Verify.AbstractVaultWithdrawExists.Accs) (burn payout mk nm : UInt64)
    (u t : SvmState) (b : TxSlotBundle c metas signers ix p.program 11) (minLen : Nat := 9) : Prop where
  nd : ∀ i, b.nonDup i = true
  bindings : [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
    a.mint, a.dexVault, a.tokProg, a.percProg] =
    [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
     b.slotPtr 6, b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10]
  frame : MemStackOr b.sPre u (withdrawFootprint b)
  handler : u.cpiHandler = hCpi
  unlinked : u.linkedCalleeProgs = []
  room : 1265 ≤ u.stackSp.toNat
  hi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat
  fitCount : 11 + nm.toNat ≤ metas.length
  trailEq : 0 < nm → mk = b.slotPtr 11
  pflSize : (b.acct 5).data.size ≠ 165
  poolWr : TxCommitFrame.WritableSlot b 0
  recWr : TxCommitFrame.WritableSlot b 1
  poolOwn : (b.acct 0).owner = p.program
  recOwn : (b.acct 1).owner = p.program
  poolSz : (b.acct 0).data.size = PvOff.size.toNat
  recSz : (b.acct 1).data.size = PvRecOff.size.toNat
  ixLen : minLen ≤ ix.size
  oldMag : b.sPre.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC
  oldVault : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.vault) = b.key 0
  oldOwner : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.owner) = b.key 2
  lockOk : (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.lastDepositSlot)).toNat +
    (b.sPre.readU64 (b.dataPtr 0 + PvOff.lockupSlots)).toNat ≤ c.slot.toNat
  covered : burn ≤ b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)
  delayOk : 0 < (b.sPre.readU64 (b.dataPtr 0 + PvOff.withdrawDelaySlots)).toNat →
    burn ≤ b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) ∧
    b.sPre.readU64 (b.dataPtr 1 + PvRecOff.withdrawUnlockSlot) ≤ c.slot
  closed : b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares) = burn →
    u.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_CLOSED
  partialEff : b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares) ≠ burn →
    (u.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat =
      (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat - burn.toNat ∧
    (u.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat =
      (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat -
        burn.toNat ∧
    u.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC ∧
    readPubkey u (b.dataPtr 1 + PvRecOff.vault) = b.key 0 ∧
    readPubkey u (b.dataPtr 1 + PvRecOff.owner) = b.key 2
  tim : timing p (commitTx c metas signers u) = timing p c
  cpiRun : Percolator.Verify.AbstractVaultWithdrawExists.hwCpi a payout mk nm u = .ok () t

theorem wd_bookkeeping {p : Pool} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {t : SvmState} (hk : p.kind = .vault)
    (bounds : AgaveTxBounds c metas signers ix) (inv : PoolLedger p c)
    (run : handleWithdrawVault ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () t) :
    ∃ a payout mk nm u b, WdStaged p c metas signers ix hCpi a (byteArrayReadU64 ix 1) payout mk nm u t b := by
  obtain ⟨a, entry, slot, clocked, hRecOwn, hClk, hNav⟩ := wd_entry_extra run
  obtain ⟨b, pb⟩ := wd_pre_bundle bounds entry hRecOwn
  obtain ⟨hsp0', hslot0', hhand0', hlink0'⟩ := stc_fields c metas signers ix p.program hCpi
  have hmem0' : (serializeTxWithCpi c metas signers ix p.program hCpi).mem = b.sPre.mem :=
    serializeTxWithCpi_mem c metas signers ix p.program hCpi
  generalize serializeTxWithCpi c metas signers ix p.program hCpi = initial at hClk hsp0' hslot0' hhand0' hlink0' hmem0'
  have hHi0 : initial.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_of_eq (congrArg UInt64.toNat hsp0')
  have hRm0 : 10000 ≤ initial.stackSp.toNat := by
    rw [hsp0']
    decide
  obtain ⟨hSlEq, hClkFr, hClkSt, hClkCfg⟩ := wd_clock_extra (by omega) hHi0 hClk
  obtain ⟨mk, cap, nm, qSt, vSt, aligned, hLockClk, hQFr, _, hNavFr, hSpotFr, hNavSt, hB1,
    hFitCnt, hCursor, hPflLen, hNavCfg, hQHi, hVHi⟩ :=
    wd_nav_extra pb.vspan (pb.cntNat ▸ b.hLen) (pb.cntNat ▸ bounds.1)
      (by have := hClkSt.1
          omega) (Nat.le_trans hClkSt.2 hHi0) hNav
  obtain ⟨payout, booked, hB1Fr, hB1St, hCovAl, _, _, hDelAl, hB2, hB1Cfg⟩ :=
    wd_b1_extra pb.vspan pb.rspan pb.disjVR (by have := hNavSt.1
                                                have := hClkSt.1
                                                omega)
      (Nat.le_trans hNavSt.2 (Nat.le_trans hClkSt.2 hHi0)) hB1
  obtain ⟨u, hB2Fr, hB2St, hClosed, hPart, hB2Cfg, hCpiRun⟩ :=
    wd_b2_extra pb.rFull pb.oSpan pb.disjRO (by have := hB1St.1
                                                have := hNavSt.1
                                                have := hClkSt.1
                                                omega)
      (Nat.le_trans hB1St.2 (Nat.le_trans hNavSt.2 (Nat.le_trans hClkSt.2 hHi0))) hCovAl hB2
  have hQH := Nat.le_trans hQHi (Nat.le_trans hClkSt.2 hHi0)
  have hVH := Nat.le_trans hVHi (Nat.le_trans hClkSt.2 hHi0)
  have hF0 : MemStackOr b.sPre initial (withdrawFootprint b) := fun x _ => congrFun hmem0' x
  have hFW {s1 s2 : SvmState} (f : MemStackOr s1 s2 (fun _ => False)) :
      MemStackOr s1 s2 (withdrawFootprint b) := f.weaken (fun _ h => h.elim)
  have hVaultW {s1 s2 : SvmState}
      (f : MemStackOr s1 s2 (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8)) :
      MemStackOr s1 s2 (withdrawFootprint b) :=
    f.weaken fun _ hx => by
      rw [pb.ev] at hx
      exact wd_dirty_mem (i := 0) b pb.nd (by decide) (by rw [pb.poolSz]
                                                          decide) hx
  have hB1W : MemStackOr aligned booked (withdrawFootprint b) := hB1Fr.weaken (fun _ hx => by
    rcases hx with h0 | h1
    · rw [pb.ev] at h0
      exact wd_dirty_mem (i := 0) b pb.nd (by decide) (by rw [pb.poolSz]
                                                          decide) h0
    · rw [pb.er] at h1
      exact wd_dirty_mem (i := 1) b pb.nd (by decide) (by rw [pb.recSz]
                                                          decide) h1)
  have hB2W : MemStackOr booked u (withdrawFootprint b) := hB2Fr.weaken (fun x hx => by
    rcases hx with h0 | h1 | h2
    · rw [pb.er] at h0
      have h0' : inSpan (b.dataPtr 1 + 0) PvRecOff.size x := by
        simpa only [UInt64.add_zero, TxSlotBundle.dataPtr, AccountView.dataPtr] using h0
      exact wd_dirty_mem (i := 1) b pb.nd (by decide) (by rw [pb.recSz]
                                                          decide) h0'
    · exact Or.inr (Or.inl (pb.er ▸ h1))
    · exact Or.inr (Or.inr (pb.eo ▸ h2)))
  have hPreAl : MemStackOr b.sPre aligned (withdrawFootprint b) :=
    hF0.trans_same ((hFW hClkFr).trans_same ((hVaultW hQFr).trans_same
      ((hFW (hNavFr.to_memStackOr hQH)).trans_same (hFW (hSpotFr.to_memStackOr hVH)))))
  have hFrame : MemStackOr b.sPre u (withdrawFootprint b) :=
    hPreAl.trans_same (hB1W.trans_same hB2W)
  have hF0' : MemStackOr b.sPre initial (fun _ => False) := fun x _ => congrFun hmem0' x
  have hPreClk : MemStackOr b.sPre clocked (fun _ => False) := hF0'.trans_same hClkFr
  have hBurnAl : aligned.readU64 (entry.slice.ptr + 1) = byteArrayReadU64 ix 1 :=
    wd_burn_read (hCpi := hCpi) bounds pb.nd pb.ixEq pb.ixLen hPreAl
  obtain ⟨hRecAl, hRecBk⟩ := wd_rec_prefix_mem pb.vspan pb.rspan pb.disjVR hPreClk hQFr hNavFr
    hQH hSpotFr hVH hB1Fr
  have hVaultField (off : UInt64) (hf : off.toNat + 8 ≤ PvOff.size.toNat)
      (hd1 : off.toNat + 8 ≤ PvOff.totalShares.toNat ∨ PvOff.totalShares.toNat + 8 ≤ off.toNat)
      (hd2 : off.toNat + 8 ≤ PvOff.totalPendingShares.toNat) :=
    wd_vault_u64_pres (p0 := a.vault) (p1 := a.receipt) (p2 := a.owner)
      pb.vspan pb.rspan pb.rFull pb.oSpan pb.disjVR
      (by rw [pb.ev, pb.er]
          exact FrameAuto.slots_disjoint pb.sp0 pb.sp1F (by decide) (pb.nd 0) (pb.nd 1))
      (by rw [pb.ev, pb.eo]
          exact FrameAuto.slots_disjoint pb.sp0 pb.sp2H (by decide) (pb.nd 0) (pb.nd 2))
      hPreClk hQFr hNavFr hQH hSpotFr hVH hB1Fr hB2Fr hf hd1 hd2
  have hLockPres := pb.ev ▸ hVaultField PvOff.lockupSlots (by decide) (Or.inl (by decide)) (by decide)
  have hDelPres := pb.ev ▸ hVaultField PvOff.withdrawDelaySlots (by decide) (Or.inr (by decide)) (by decide)
  have hTim := wd_timing_eq hk bounds inv pb.nd pb.poolWr pb.poolSz pb.recSz hFrame
    hLockPres.2.2 hDelPres.2.2
  have hTrailEq : 0 < nm → mk = b.slotPtr 11 := fun hpos => by
    obtain ⟨w, hwFr, hCur⟩ := hCursor hpos
    exact wd_trail_eq (hCpi := hCpi) bounds pb.nd
      (hF0.trans_same ((hFW hClkFr).trans_same (hVaultW hwFr))) (by simpa only [pb.epr] using hCur)
  have hPflSz : (b.acct 5).data.size ≠ 165 := by
    obtain ⟨w, hwFr, hSz⟩ := hPflLen
    exact wd_pfl_size pb.nd
      (hF0.trans_same ((hFW hClkFr).trans_same (hVaultW hwFr))) (by simpa only [pb.epfl] using hSz)
  have hCfgU : DepCfg initial u :=
    ⟨hB2Cfg.1.trans (hB1Cfg.1.trans (hNavCfg.1.trans hClkCfg.1)),
     hB2Cfg.2.trans (hB1Cfg.2.trans (hNavCfg.2.trans hClkCfg.2))⟩
  have hRecBkSp : SpanValid a.receipt.dataPtr PvRecOff.cumShareSlots := pb.rspan.mono (by decide)
  have hAlR (off : UInt64) (hf : off.toNat + 8 ≤ PvRecOff.size.toNat) :
      aligned.readU64 (a.receipt.dataPtr + off) = b.sPre.readU64 (a.receipt.dataPtr + off) :=
    (hRecAl.readU64 pb.rspan hf).symm
  rw [hBurnAl, hAlR PvRecOff.shares (by decide), pb.er] at hCovAl hClosed hPart
  rw [pb.er] at hRecBk hRecBkSp
  refine ⟨a, payout, mk, nm, u, b, pb.nd,
    by simp only [pb.ev, pb.er, pb.eo, pb.ed, pb.edx, pb.epfl, pb.eauth, pb.emt, pb.edv, pb.etp, pb.epr],
    hFrame, hCfgU.1.trans hhand0',
    hCfgU.2.trans hlink0',
    by have := hB2St.1
       have := hB1St.1
       have := hNavSt.1
       have := hClkSt.1
       omega,
    Nat.le_trans hB2St.2 (Nat.le_trans hB1St.2 (Nat.le_trans hNavSt.2 (Nat.le_trans hClkSt.2 hHi0))),
    by rwa [pb.cntNat] at hFitCnt, hTrailEq, hPflSz, pb.poolWr, pb.recWr, pb.poolOwn, pb.recOwn,
    pb.poolSz, pb.recSz, pb.ixLen, pb.oldMag, pb.oldVault, pb.oldOwner, ?_, hCovAl, ?_, hClosed, ?_,
    hTim, hCpiRun⟩
  · rw [wd_u64_out hPreClk pb.rspan (off := PvRecOff.lastDepositSlot) (by decide) (fun _ _ h => h),
      pb.er, pb.ev, show clocked.readU64 (AccountView.dataPtr (b.slotPtr 0) + PvOff.lockupSlots) = _ from hLockPres.1,
      hSlEq, hslot0'] at hLockClk
    exact hLockClk
  · intro hpos
    rw [hBurnAl, hAlR PvRecOff.pendingWithdrawShares (by decide), hAlR PvRecOff.withdrawUnlockSlot (by decide),
      pb.er, pb.ev,
      show aligned.readU64 (AccountView.dataPtr (b.slotPtr 0) + PvOff.withdrawDelaySlots) = _ from hDelPres.2.1,
      hSlEq, hslot0'] at hDelAl
    exact hDelAl hpos
  · intro hne
    obtain ⟨hs, hp, hm, hv, ho⟩ := hPart hne
    rw [← hRecBk.readU64 hRecBkSp (off := PvRecOff.pendingWithdrawShares) (by decide)] at hp
    exact ⟨hs, hp, hm.trans ((hRecBk.readU32 hRecBkSp (by decide)).symm.trans pb.oldMag),
      hv.trans ((hRecBk.readPubkey hRecBkSp (by decide)).symm.trans pb.oldVault),
      ho.trans ((hRecBk.readPubkey hRecBkSp (by decide)).symm.trans pb.oldOwner)⟩

end Percolator.Verify.AbstractSameSlotPoolVaultWdBook

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolVaultWdBook."
