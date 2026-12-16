import Percolator.Verify.AbstractInsWithdrawExists
import Percolator.Verify.AbstractReduceOnlySeq
import LeanSVM.Verify.TxForward
import LeanSVM.Verify.DispatchFrameTactic

namespace Percolator.Verify.AbstractInsRequestCloseExists

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner
  requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxForward
  LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.DispatchFrameTactic
open Percolator Percolator.InsuranceModule
open Percolator.Verify.AbstractInsWithdrawExists
open Percolator.Verify.AbstractReduceOnlySeq (seq seq_pure)
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)

/-- Hypotheses for `handleCloseReceipt_exists`: the parsed two-account input, every
    guard of `handleCloseReceipt` as a decidable fact at `s`, no lamport overflow, and
    the account-memory layout with pairwise disjoint lamport/data spans. -/
structure CloseHyps (s : SvmState) (input : Ptr) (receipt owner : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : Prop where
  parsed : Input.parseStrict2 input PErr.aliasedAccounts s =
    .ok (receipt, owner, ix, progId) s
  wRec : (s.readU8 (receipt + ABI.accIsWritableOffset) != 0) = true
  wOwn : (s.readU8 (owner + ABI.accIsWritableOffset) != 0) = true
  signer : (s.readU8 (owner + ABI.accIsSignerOffset) != 0) = true
  ownRec : decide (readPubkey s receipt.ownerPtr = readPubkey s progId) = true
  lenRec : (s.readU64 (receipt + ABI.accDataLenOffset) == InsRecOff.size) = true
  magic : (s.readU32 (receipt.dataPtr + InsRecOff.magic) == MAGIC_INS_RECPT) = true
  ownKey : decide (readPubkey s (receipt.dataPtr + InsRecOff.owner) =
    readPubkey s owner.keyPtr) = true
  shares0 : (s.readU64 (receipt.dataPtr + InsRecOff.shares) == 0) = true
  pend0 : (s.readU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares) == 0) = true
  fitLam : (s.readU64 (owner + ABI.accLamportsOffset)).toNat +
    (s.readU64 (receipt + ABI.accLamportsOffset)).toNat < 2 ^ 64
  layRec : inAccMem receipt.dataPtr 136
  fitZero : receipt.dataPtr.toNat + (0 : UInt64).toNat +
    (InsRecOff.size >>> 3).toNat * 8 < 2 ^ 64
  fitMag : (receipt.dataPtr + InsRecOff.magic).toNat + 4 ≤ 2 ^ 64
  fitOwnLam : (owner + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64
  fitRecLam : (receipt + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64
  layOwnH : inAccMem owner 88
  layRecH : inAccMem receipt 88
  disjOwn : (owner + ABI.accLamportsOffset).toNat + 8 ≤ receipt.dataPtr.toNat ∨
    receipt.dataPtr.toNat + 136 ≤ (owner + ABI.accLamportsOffset).toNat
  disjRecLam : (receipt + ABI.accLamportsOffset).toNat + 8 ≤ receipt.dataPtr.toNat ∨
    receipt.dataPtr.toNat + 136 ≤ (receipt + ABI.accLamportsOffset).toNat
  disjLams : (owner + ABI.accLamportsOffset).toNat + 8 ≤
      (receipt + ABI.accLamportsOffset).toNat ∨
    (receipt + ABI.accLamportsOffset).toNat + 8 ≤ (owner + ABI.accLamportsOffset).toNat

/-- Footprint of `handleCloseReceipt`: receipt data and the two lamport words. -/
def CloseWall (receipt owner : AccountView) (x : Ptr) : Prop :=
  inSpan receipt.dataPtr InsRecOff.size x ∨
  inSpan (owner + ABI.accLamportsOffset) 8 x ∨
  inSpan (receipt + ABI.accLamportsOffset) 8 x

/-- Post-state of `handleCloseReceipt`: receipt zeroed and stamped closed, its rent
    lamports credited exactly to the owner. -/
def ClosePost (s s1 : SvmState) (receipt owner : AccountView) : Prop :=
  MemStackOr s s1 (CloseWall receipt owner) ∧
  s1.readU32 (receipt.dataPtr + InsRecOff.magic) = MAGIC_CLOSED ∧
  s1.readU64 (receipt.dataPtr + InsRecOff.shares) = 0 ∧
  s1.readU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares) = 0 ∧
  (∀ x, inSpan (receipt.dataPtr + 4) 132 x → s1.mem x = 0) ∧
  s1.readU64 (receipt + ABI.accLamportsOffset) = 0 ∧
  s1.readU64 (owner + ABI.accLamportsOffset) =
    s.readU64 (owner + ABI.accLamportsOffset) +
      s.readU64 (receipt + ABI.accLamportsOffset)

/-- Constructive existence of `handleCloseReceipt` for an emptied receipt
    (`shares = 0`, `pendingShares = 0`) signed by its owner. -/
theorem handleCloseReceipt_exists {s : SvmState} {input : Ptr}
    {receipt owner : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (H : CloseHyps s input receipt owner ix progId) :
    ∃ s1, handleCloseReceipt input s = .ok () s1 ∧ ClosePost s s1 receipt owner := by
  obtain ⟨hp, hwR, hwO, hsO, hoR, hlen, hmag, hown, hsh, hpend, hfit, hlR, hfz, hfM, hfOL,
    hfRL, hlO, hlH, hdO, hdR, hdL⟩ := H
  have h136 : (InsRecOff.size >>> 3).toNat * 8 = 136 := rfl
  have hsz : InsRecOff.size.toNat = 136 := rfl
  have e4 : (4 : UInt64).toNat = 4 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have hrOff := addn hlR
  have emg : (receipt.dataPtr + InsRecOff.magic).toNat = receipt.dataPtr.toNat := hrOff _ (by decide)
  unfold handleCloseReceipt
  show ∃ u, _ ∧ _
  iterate 18 svm_fwd_step using [fwd_of_eq hp,
    fwd_zeroWords receipt.dataPtr 0 (InsRecOff.size >>> 3) s hfz]
  rename_i _zU w _zCert _zPost _zSp zByte zWord zMem
  rw [u64_add_0] at zByte zWord zMem
  let t1 := w.writeU32 (receipt.dataPtr + InsRecOff.magic) MAGIC_CLOSED
  have hfW := WireAuto.CpiBufAuto.memStackOr_writeU32 (s := w) MAGIC_CLOSED hfM
  have hf1 : MemStackOr s t1 (inSpan receipt.dataPtr InsRecOff.size) :=
    (zMem.weaken fun x hx => by
      unfold inSpanNat at hx
      unfold inSpan
      omega).trans_same (hfW.weaken fun x hx => by
      unfold inSpan at hx ⊢
      omega)
  have hownM := WireAuto.CpiBufAuto.inAccMem_sub hlO (off := ABI.accLamportsOffset) (w := 8) (by decide)
  have hrecM := WireAuto.CpiBufAuto.inAccMem_sub hlH (off := ABI.accLamportsOffset) (w := 8) (by decide)
  let own1 := t1.readU64 (owner + ABI.accLamportsOffset)
  let rec1 := t1.readU64 (receipt + ABI.accLamportsOffset)
  have hOwn1 : own1 = s.readU64 (owner + ABI.accLamportsOffset) :=
    WireAuto.CpiBufAuto.readU64_outside_writes hf1 hownM fun x hx hw => by
      unfold inSpan at hx hw
      omega
  have hRec1 : rec1 = s.readU64 (receipt + ABI.accLamportsOffset) :=
    WireAuto.CpiBufAuto.readU64_outside_writes hf1 hrecM fun x hx hw => by
      unfold inSpan at hx hw
      omega
  have hfit1 : own1.toNat + rec1.toNat < 2 ^ 64 := by
    rw [hOwn1, hRec1]
    exact hfit
  let t2 := t1.writeU64 (owner + ABI.accLamportsOffset) (own1 + rec1)
  let t3 := t2.writeU64 (receipt + ABI.accLamportsOffset) 0
  obtain ⟨u3, hlog, hmem3, _hsp3⟩ := log_run EVT_INS_CLOSE rec1 0 0 0 t3
  have hf2 := WireAuto.CpiBufAuto.memStackOr_writeU64 (s := t1) (own1 + rec1) hfOL
  have hf3 := WireAuto.CpiBufAuto.memStackOr_writeU64 (s := t2) 0 hfRL
  have hRd64 : ∀ pp : Ptr, u3.readU64 pp = t3.readU64 pp :=
    fun pp => congrArg (fun m => memReadU64 m pp) hmem3
  have hWord0 : ∀ off : UInt64, 4 ≤ off.toNat → off.toNat ≤ 128 →
      u3.readU64 (receipt.dataPtr + off) = 0 := fun off ho4 ho => by
    have eoff := hrOff off (by omega)
    rw [hRd64, rdW (by omega) hfRL (by omega), rdW (by omega) hfOL (by omega),
      WireAuto.CpiBufAuto.readU64_outside_writes hfW (WireAuto.CpiBufAuto.inAccMem_sub hlR (by omega))
        fun x hx hw => by
          unfold inSpan at hx hw
          omega]
    exact zWord _ (by omega) (by omega)
  refine ⟨u3, bind_step (fwd_storeU32 receipt.dataPtr InsRecOff.magic MAGIC_CLOSED w hfM).run
    (bind_step rfl (bind_step rfl (bind_step (fwd_checkedAdd64 own1 rec1 t1 hfit1).run
      (bind_step rfl (bind_step rfl hlog))))), ?_, ?_, hWord0 _ (by decide) (by decide),
    hWord0 _ (by decide) (by decide), ?_, ?_, ?_⟩
  · intro x hx
    rw [hmem3]
    exact (((hf1.trans_union hf2).trans_union hf3).weaken fun _ h => or_assoc.mp h) x hx
  · rw [show u3.readU32 _ = t3.readU32 _ from congrArg (fun m => memReadU32 m _) hmem3,
      WireAuto.CpiBufAuto.readU32_outside_writes (hf2.trans_union hf3)
        (WireAuto.CpiBufAuto.inAccMem_sub hlR (off := InsRecOff.magic) (w := 4) (by decide)) fun x hx hw => by
        unfold inSpan at hx hw
        omega]
    exact readU32_writeU32_same w (receipt.dataPtr + InsRecOff.magic) MAGIC_CLOSED
  · intro x hx
    unfold inSpan at hx
    rw [hrOff 4 (by decide), show (132 : UInt64).toNat = 132 from rfl] at hx
    rw [hmem3, mem_writeU64_outside_span t2 _ x 0 hfRL (by
        unfold inSpan
        omega), mem_writeU64_outside_span t1 _ x _ hfOL (by
        unfold inSpan
        omega), mem_writeU32_outside w _ x _ hfM (by
        unfold inSpan
        omega)]
    exact zByte x (by
      unfold inSpanNat
      omega)
  · rw [hRd64]
    exact SvmState.readU64_writeU64_same t2 (receipt + ABI.accLamportsOffset) 0
  · rw [hRd64, rdW hfOL hfRL (by omega)]
    exact (SvmState.readU64_writeU64_same t1 _ _).trans (by rw [hOwn1, hRec1])

end Percolator.Verify.AbstractInsRequestCloseExists

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsRequestCloseExists."
