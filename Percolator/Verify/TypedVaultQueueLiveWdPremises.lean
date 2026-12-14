import Percolator.Verify.TypedVaultQueueLiveWitnessFixture
import Percolator.Verify.TypedVaultCpiDischarge
import Percolator.Verify.TypedVaultQueueCpiDepKeys
import LeanSVM.Verify.Hygiene

/-!
Fast symbolic readback premises (`wd_hdr`, `wd_lay`, `wd_nav`, `wd_b1`, `wd_queue`, `wd_fresh`)
for the positive-payout (`249 > 0`) delayed withdrawal state `wWdS0Flat`. Uses
`ChainLiveness.serializeTx_slot_*` readback lemmas so `wWdS0Flat.mem` is never linearly evaluated
per byte in the kernel.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueLiveWdPremises

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.TypedVaultQueueNiFixture Percolator.Verify.TypedVaultQueueLiveCfg
open Percolator.Verify.TypedVaultQueueLiveWitnessFixture Percolator.Verify.TypedVaultQueueCpiDepKeys
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedVaultWithdrawFinal Percolator.Verify.TypedVaultWithdrawFull
open Percolator.Verify.TypedVaultCpiDischarge Percolator.Verify.TypedVaultOpenDelayedDischarge

private instance (p : Ptr) (n : Nat) : Decidable (inAccMem p n) :=
  inferInstanceAs (Decidable (_ ∧ _))
private instance (p n q m : UInt64) : Decidable (spansDisjoint p n q m) :=
  inferInstanceAs (Decidable (_ ∨ _))

def wdSpecs : List SerializedAccSpec := txAccSpecs wChain2Flat wWdMetas [wLpAOwn]
def wdAcc (i : Nat) : AccountView := accPtr ACC_MEM_LO wdSpecs i
def wdAccs : Accs :=
  ⟨wdAcc 0, wdAcc 1, wdAcc 2, wdAcc 3, wdAcc 4, wdAcc 5, wdAcc 6, wdAcc 7, wdAcc 8, wdAcc 9, wdAcc 10⟩
def wdIxSlice : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO wdSpecs + 8, UInt64.ofNat wWdIx.size⟩
def wdProgPtr : Ptr := afterAccsPtr ACC_MEM_LO wdSpecs + 8 + UInt64.ofNat wWdIx.size

private theorem wd_mem_eq :
    wWdS0Flat.mem = (serializeTx wChain2Flat wWdMetas [wLpAOwn] wWdIx vVaultProg).mem :=
  serializeTxWithCpi_mem wChain2Flat wWdMetas [wLpAOwn] wWdIx vVaultProg vDepCpi

private theorem mem_readU8 {s1 s2 : SvmState} (h : s1.mem = s2.mem) (p : Ptr) :
    s1.readU8 p = s2.readU8 p := congrFun h p
private theorem mem_readU32 {s1 s2 : SvmState} (h : s1.mem = s2.mem) (p : Ptr) :
    s1.readU32 p = s2.readU32 p := by simp only [SvmState.readU32, h]
private theorem mem_readU64 {s1 s2 : SvmState} (h : s1.mem = s2.mem) (p : Ptr) :
    s1.readU64 p = s2.readU64 p := by simp only [SvmState.readU64, mem_readU32 h]
private theorem mem_readPk {s1 s2 : SvmState} (h : s1.mem = s2.mem) (p : Ptr) :
    readPubkey s1 p = readPubkey s2 p := by simp only [readPubkey, mem_readU64 h]

theorem wd_isDup_false (j : Nat) (hj : j < wWdMetas.length) :
    ((txAccSpecs wChain2Flat wWdMetas [wLpAOwn])[j]'(by
      rw [txAccSpecs_length]
      exact hj)).isDup = false := by
  have hAll : ∀ i : Fin 11, ((txAccSpecs wChain2Flat wWdMetas [wLpAOwn])[i.val]'(by
      rw [txAccSpecs_length]
      exact i.isLt)).isDup = false := by
    decide +kernel
  exact hAll ⟨j, hj⟩

theorem wd_nonDup (j : Nat) (hj : j < wWdMetas.length) :
    wWdS0Flat.readU8 (wdAcc j) = ABI.nonDupMarker :=
  (mem_readU8 wd_mem_eq _).trans
    (ChainLiveness.serializeTx_slot_nonDup wChain2Flat wWdMetas [wLpAOwn] wWdIx vVaultProg
      wWdBoundsFlat hj (wd_isDup_false j hj))

theorem wd_key (j : Nat) (hj : j < wWdMetas.length) :
    accKey wWdS0Flat (wdAcc j) = (wWdMetas[j]'hj).key :=
  (mem_readPk wd_mem_eq _).trans
    (ChainLiveness.serializeTx_slot_accKey wChain2Flat wWdMetas [wLpAOwn] wWdIx vVaultProg
      wWdBoundsFlat hj (wd_isDup_false j hj))

theorem wd_owner (j : Nat) (hj : j < wWdMetas.length) :
    accOwner wWdS0Flat (wdAcc j) = (wChain2Flat.acctOrEmpty (wWdMetas[j]'hj).key).owner :=
  (mem_readPk wd_mem_eq _).trans
    (ChainLiveness.serializeTx_slot_accOwner wChain2Flat wWdMetas [wLpAOwn] wWdIx vVaultProg
      wWdBoundsFlat hj (wd_isDup_false j hj))

theorem wd_dataLen (j : Nat) (hj : j < wWdMetas.length) :
    wWdS0Flat.readU64 (wdAcc j + ABI.accDataLenOffset) =
      UInt64.ofNat (wChain2Flat.acctOrEmpty (wWdMetas[j]'hj).key).data.size :=
  (mem_readU64 wd_mem_eq _).trans
    (ChainLiveness.serializeTx_slot_accDataLen wChain2Flat wWdMetas [wLpAOwn] wWdIx vVaultProg
      wWdBoundsFlat hj (wd_isDup_false j hj))

theorem wd_progId_eq : readPubkey wWdS0Flat wdProgPtr = vVaultProg :=
  (mem_readPk wd_mem_eq _).trans (serializeTx_progId_eq wChain2Flat wWdMetas [wLpAOwn] wWdIx vVaultProg wWdBoundsFlat)

theorem wd_readU8 (j : Nat) (hj : j < wWdMetas.length) {acct : ChainAcct}
    (hA : wChain2Flat.accts (wWdMetas[j]'hj).key = some acct) (off : UInt64)
    (hFit : off.toNat < acct.data.size) :
    wWdS0Flat.readU8 (AccountView.dataPtr (wdAcc j) + off) = byteArrayRead acct.data off.toNat :=
  (mem_readU8 wd_mem_eq _).trans
    (ChainLiveness.serializeTx_slot_readU8_at wChain2Flat wWdMetas [wLpAOwn] wWdIx vVaultProg
      wWdBoundsFlat hj (wd_isDup_false j hj) hA off hFit)

theorem wd_readU32 (j : Nat) (hj : j < wWdMetas.length) {acct : ChainAcct}
    (hA : wChain2Flat.accts (wWdMetas[j]'hj).key = some acct) (off : UInt64)
    (hFit : off.toNat + 4 ≤ acct.data.size) :
    wWdS0Flat.readU32 (AccountView.dataPtr (wdAcc j) + off) = byteArrayReadU32 acct.data off.toNat :=
  (mem_readU32 wd_mem_eq _).trans
    (ChainLiveness.serializeTx_slot_readU32_at wChain2Flat wWdMetas [wLpAOwn] wWdIx vVaultProg
      wWdBoundsFlat hj (wd_isDup_false j hj) hA off hFit)

theorem wd_readU64 (j : Nat) (hj : j < wWdMetas.length) {acct : ChainAcct}
    (hA : wChain2Flat.accts (wWdMetas[j]'hj).key = some acct) (off : UInt64)
    (hFit : off.toNat + 8 ≤ acct.data.size) :
    wWdS0Flat.readU64 (AccountView.dataPtr (wdAcc j) + off) = byteArrayReadU64 acct.data off.toNat :=
  (mem_readU64 wd_mem_eq _).trans
    (ChainLiveness.serializeTx_slot_readU64_at wChain2Flat wWdMetas [wLpAOwn] wWdIx vVaultProg
      wWdBoundsFlat hj (wd_isDup_false j hj) hA off hFit)

theorem wd_readPk (j : Nat) (hj : j < wWdMetas.length) {acct : ChainAcct}
    (hA : wChain2Flat.accts (wWdMetas[j]'hj).key = some acct) (off : UInt64)
    (hFit : off.toNat + 32 ≤ acct.data.size) :
    readPubkey wWdS0Flat (AccountView.dataPtr (wdAcc j) + off) = byteArrayReadPubkey acct.data off.toNat :=
  (mem_readPk wd_mem_eq _).trans
    (ChainLiveness.serializeTx_slot_readPubkey_at wChain2Flat wWdMetas [wLpAOwn] wWdIx vVaultProg
      wWdBoundsFlat hj (wd_isDup_false j hj) hA off hFit)

theorem wd_splBal (j : Nat) (hj : j < wWdMetas.length) {acct : ChainAcct}
    (hA : wChain2Flat.accts (wWdMetas[j]'hj).key = some acct) (hSz : 72 ≤ acct.data.size) :
    splBalance wWdS0Flat (wdAcc j) = acct.splAmount :=
  (mem_readU64 wd_mem_eq _).trans
    (ChainLiveness.serializeTx_slot_splAmount wChain2Flat wWdMetas [wLpAOwn] wWdIx vVaultProg
      wWdBoundsFlat hj (wd_isDup_false j hj) hA hSz)

theorem wd_ix_readU64_1 : wWdS0Flat.readU64 (wdIxSlice.ptr + 1) = 500 := by
  have h := serializeTx_ix_readU64 wWdBoundsFlat (progId := vVaultProg) (s := wWdS0Flat)
    (fun x _ => congrFun wd_mem_eq x) (off := 1) (by decide)
  rw [show wdIxSlice.ptr + 1 = afterAccsPtr ACC_MEM_LO (txAccSpecs wChain2Flat wWdMetas [wLpAOwn]) + 8 +
      UInt64.ofNat 1 from rfl, h]
  decide

theorem wd_ix_readU8_0 : wWdS0Flat.readU8 wdIxSlice.ptr = 3 := by
  rw [mem_readU8 wd_mem_eq]
  have h := ChainLiveness.serializeTx_ix_readU8 wChain2Flat wWdMetas [wLpAOwn] wWdIx vVaultProg
    wWdBoundsFlat 0 (by decide)
  have hB : byteArrayRead wWdIx 0 = 3 := by decide
  simpa only [wdIxSlice, wdSpecs, show UInt64.ofNat 0 = 0 from rfl, u64_add_0, hB] using h

private theorem wd_isSigner_2 : wWdS0Flat.readU8 (wdAcc 2 + ABI.accIsSignerOffset) ≠ 0 := by
  rw [mem_readU8 wd_mem_eq]
  exact (ChainLiveness.serializeTx_slot_accIsSigner wChain2Flat wWdMetas [wLpAOwn] wWdIx vVaultProg
    wWdBoundsFlat (j := 2) (by decide) (wd_isDup_false 2 (by decide))).mpr (by decide)

private theorem wd_isWritable (j : Nat) (hj : j < wWdMetas.length)
    (hW : metaIsWritable wWdMetas (wWdMetas[j]'hj).key = true) :
    wWdS0Flat.readU8 (wdAcc j + ABI.accIsWritableOffset) ≠ 0 := by
  rw [mem_readU8 wd_mem_eq]
  exact (ChainLiveness.serializeTx_slot_accIsWritable wChain2Flat wWdMetas [wLpAOwn] wWdIx vVaultProg
    wWdBoundsFlat hj (wd_isDup_false j hj)).mpr hW

theorem wd_valid : ValidSerializedInput wWdS0Flat ACC_MEM_LO wdSpecs (UInt64.ofNat wWdIx.size) :=
  validInput_linkedCpi (hCpi := vDepCpi) (linked := [pubkeyToBytes vPercProg])
    (progId := vVaultProg) wWdBoundsFlat

theorem wd_hdr : HdrN 11 ACC_MEM_LO wdAccs wdIxSlice wdProgPtr wWdS0Flat := by
  have hv := wd_valid
  have hL0 : wChain2Flat.accts (wWdMetas[0]'(by decide)).key =
      some (wAcct vVaultKey vVaultProg wVaultAfterReqData) := rfl
  have hL1 : wChain2Flat.accts (wWdMetas[1]'(by decide)).key =
      some (wAcct wLpARec vVaultProg wLpARecAfterReqData) := rfl
  have hND : ∀ j : Nat, (hj : j < 11) → (wWdS0Flat.readU8 (wdAcc j) == ABI.nonDupMarker) = true :=
    fun j hj => beq_iff_eq.mpr (wd_nonDup j hj)
  have hW : ∀ j : Nat, (hj : j < 11) → metaIsWritable wWdMetas (wWdMetas[j]'hj).key = true →
      (wWdS0Flat.readU8 (wdAcc j + ABI.accIsWritableOffset) != 0) = true :=
    fun j hj hw => bne_iff_ne.mpr (wd_isWritable j hj hw)
  have hK : ∀ j : Nat, (hj : j < 11) → readPubkey wWdS0Flat (wdAcc j).keyPtr = (wWdMetas[j]'hj).key :=
    fun j hj => wd_key j hj
  have hO : ∀ j : Nat, (hj : j < 11) → readPubkey wWdS0Flat (wdAcc j).ownerPtr =
      (wChain2Flat.acctOrEmpty (wWdMetas[j]'hj).key).owner :=
    fun j hj => wd_owner j hj
  have hTokW : wWdS0Flat.readU64 ((wdAcc 9).keyPtr + 0) = SPL_TOK_W0 ∧
      wWdS0Flat.readU64 ((wdAcc 9).keyPtr + 8) = SPL_TOK_W1 ∧
      wWdS0Flat.readU64 ((wdAcc 9).keyPtr + 16) = SPL_TOK_W2 ∧
      wWdS0Flat.readU64 ((wdAcc 9).keyPtr + 24) = SPL_TOK_W3 := by
    have hEq := congrArg (fun p : Pubkey => (p.w0, p.w1, p.w2, p.w3)) (hK 9 (by decide))
    simp only [readPubkey, Prod.mk.injEq] at hEq
    refine ⟨?_, hEq.2.1.trans (by decide), hEq.2.2.1.trans (by decide), hEq.2.2.2.trans (by decide)⟩
    rw [u64_add_0]
    exact hEq.1.trans (by decide)
  refine ⟨hv.parseIxOnly_valid, hv.nextCursor_at (k := 0) (by decide),
    hv.nextCursor_at (k := 1) (by decide), hv.nextCursor_at (k := 2) (by decide),
    hv.nextCursor_at (k := 3) (by decide), hv.nextCursor_at (k := 4) (by decide),
    hv.nextCursor_at (k := 5) (by decide), hv.nextCursor_at (k := 6) (by decide),
    hv.nextCursor_at (k := 7) (by decide), hv.nextCursor_at (k := 8) (by decide),
    hv.nextCursor_at (k := 9) (by decide), by decide,
    hND 0 (by decide), hND 1 (by decide), hND 2 (by decide), hND 3 (by decide), hND 4 (by decide),
    hND 5 (by decide), hND 6 (by decide), hND 7 (by decide), hND 8 (by decide), hND 9 (by decide),
    hND 10 (by decide), bne_iff_ne.mpr wd_isSigner_2, hW 0 (by decide) (by decide),
    hW 1 (by decide) (by decide), hW 2 (by decide) (by decide),
    by simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
       dsimp only [wdAccs]
       rw [hK 1 (by decide), hK 2 (by decide)]
       decide,
    by refine decide_eq_true ?_
       dsimp only [wdAccs]
       rw [hO 0 (by decide), wd_progId_eq]
       decide,
    by dsimp only [wdAccs]
       rw [wd_dataLen 0 (by decide)]
       decide +kernel,
    by dsimp only [wdAccs]
       rw [wd_readU32 0 (by decide) hL0 PvOff.magic (by decide +kernel)]
       decide +kernel,
    by refine decide_eq_true ?_
       dsimp only [wdAccs]
       rw [hK 10 (by decide), wd_readPk 0 (by decide) hL0 PvOff.percProg (by decide +kernel)]
       decide +kernel,
    by refine decide_eq_true ?_
       dsimp only [wdAccs]
       rw [hK 4 (by decide), wd_readPk 0 (by decide) hL0 PvOff.dex (by decide +kernel)]
       decide +kernel,
    by dsimp only [wdAccs]
       simp only [hTokW.1, hTokW.2.1, hTokW.2.2.1, hTokW.2.2.2, beq_self_eq_true, Bool.and_self],
    by refine decide_eq_true ?_
       dsimp only [wdAccs]
       rw [hO 1 (by decide), wd_progId_eq]
       decide,
    by dsimp only [wdAccs]
       rw [wd_dataLen 1 (by decide)]
       decide +kernel,
    by dsimp only [wdAccs]
       rw [wd_readU32 1 (by decide) hL1 PvRecOff.magic (by decide +kernel)]
       decide +kernel,
    by refine decide_eq_true ?_
       dsimp only [wdAccs]
       rw [hK 0 (by decide), wd_readPk 1 (by decide) hL1 PvRecOff.vault (by decide +kernel)]
       decide +kernel,
    by refine decide_eq_true ?_
       dsimp only [wdAccs]
       rw [hK 2 (by decide), wd_readPk 1 (by decide) hL1 PvRecOff.owner (by decide +kernel)]
       decide +kernel⟩

theorem wd_lay : Lay wdAccs wdIxSlice := by
  constructor
  all_goals decide +kernel

theorem wd_nav : NavHyp wdAccs wdIxSlice wWdS0Flat.slot wWdS0Flat := by
  have hL0 : wChain2Flat.accts (wWdMetas[0]'(by decide)).key =
      some (wAcct vVaultKey vVaultProg wVaultAfterReqData) := rfl
  have hL1 : wChain2Flat.accts (wWdMetas[1]'(by decide)).key =
      some (wAcct wLpARec vVaultProg wLpARecAfterReqData) := rfl
  have hL5 : wChain2Flat.accts (wWdMetas[5]'(by decide)).key = some wPflAcct := rfl
  have hDep := wd_readU64 1 (by decide) hL1 PvRecOff.lastDepositSlot (by decide +kernel)
  have hLck := wd_readU64 0 (by decide) hL0 PvOff.lockupSlots (by decide +kernel)
  have hPnd : wWdS0Flat.readU64 ((wdAcc 1).dataPtr + PvRecOff.pendingWithdrawShares) = 500 :=
    (wd_readU64 1 (by decide) hL1 PvRecOff.pendingWithdrawShares (by decide +kernel)).trans (by decide +kernel)
  have hTotP := wd_readU64 0 (by decide) hL0 PvOff.totalPendingShares (by decide +kernel)
  dsimp only [wdAccs]
  refine ⟨by rw [hDep, hLck]
             decide +kernel,
    decide_eq_true (by rw [hDep, hLck]
                       decide +kernel),
    Bool.or_eq_true_iff.mpr (Or.inl (by rw [wd_readU64 5 (by decide) hL5 PflOff.totalIm (by decide +kernel)]
                                        decide +kernel)),
    by simp only [wd_ix_readU64_1, hPnd, hTotP]
       decide +kernel⟩

theorem wd_b1 : B1HypFull wdAccs wdIxSlice wWdS0Flat := by
  have hL0 : wChain2Flat.accts (wWdMetas[0]'(by decide)).key =
      some (wAcct vVaultKey vVaultProg wVaultAfterReqData) := rfl
  have hL1 : wChain2Flat.accts (wWdMetas[1]'(by decide)).key =
      some (wAcct wLpARec vVaultProg wLpARecAfterReqData) := rfl
  have hL5 : wChain2Flat.accts (wWdMetas[5]'(by decide)).key = some wPflAcct := rfl
  have h2 : wWdS0Flat.readU64 ((wdAcc 0).dataPtr + PvOff.totalShares) = 2002 :=
    (wd_readU64 0 (by decide) hL0 PvOff.totalShares (by decide +kernel)).trans (by decide +kernel)
  have h3 : wWdS0Flat.readU64 ((wdAcc 1).dataPtr + PvRecOff.shares) = 500 :=
    (wd_readU64 1 (by decide) hL1 PvRecOff.shares (by decide +kernel)).trans (by decide +kernel)
  dsimp only [wdAccs]
  refine ⟨by simp only [wd_ix_readU64_1, h2, h3]
             decide,
    fun _ => by decide +kernel,
    by rw [wd_readU64 5 (by decide) hL5 PflOff.capital (by decide +kernel),
         wd_readU64 5 (by decide) hL5 PflOff.totalLockedMm (by decide +kernel)]
       decide +kernel⟩

theorem wd_queue : QueueHyp wdAccs wdIxSlice wWdS0Flat.slot wWdS0Flat := by
  have hL1 : wChain2Flat.accts (wWdMetas[1]'(by decide)).key =
      some (wAcct wLpARec vVaultProg wLpARecAfterReqData) := rfl
  dsimp only [wdAccs]
  refine ⟨fun _ => by rw [wd_readU64 1 (by decide) hL1 PvRecOff.pendingWithdrawShares (by decide +kernel)]
                      decide +kernel,
    fun _ => by rw [wd_ix_readU64_1, wd_readU64 1 (by decide) hL1 PvRecOff.pendingWithdrawShares (by decide +kernel)]
                decide +kernel,
    fun _ => by rw [wd_readU64 1 (by decide) hL1 PvRecOff.withdrawUnlockSlot (by decide +kernel)]
                decide +kernel⟩

end Percolator.Verify.TypedVaultQueueLiveWdPremises

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueLiveWdPremises."
