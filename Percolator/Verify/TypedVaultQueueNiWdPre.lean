import Percolator.Verify.TypedVaultQueueNiFixture
import Percolator.Verify.TypedVaultWithdrawExists
import LeanSVM.Verify.Hygiene

/-! # Concrete Op 3 (`WithdrawVault`) Prefix Execution Witness -/

namespace Percolator.Verify.TypedVaultQueueNiWdPre

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.TxForward
open Percolator PercolatorVault
open Percolator.Verify.TypedVaultWithdrawExists
open Percolator.Verify.TypedVaultQueueNiCommit
open Percolator.Verify.TypedVaultQueueNiReadback
open Percolator.Verify.TypedVaultQueueNiFixture

def wdSpecs : List SerializedAccSpec := txAccSpecs vChain0 vWdMetas [vWdOwn]
def wdPtr (k : Nat) : AccountView := accPtr ACC_MEM_LO wdSpecs k
def wdIxSlice : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO wdSpecs + 8, 9⟩
def wdPid : Ptr := afterAccsPtr ACC_MEM_LO wdSpecs + 8 + 9

def wdAccs : Accs :=
  ⟨wdPtr 0, wdPtr 1, wdPtr 2, wdPtr 3, wdPtr 4, wdPtr 5, wdPtr 6, wdPtr 7, wdPtr 8, wdPtr 9, wdPtr 10⟩

theorem wdValid : ValidSerializedInput vWdS0 ACC_MEM_LO wdSpecs 9 :=
  serializeTxWithLinkedCpi_valid_input (progId := vVaultProg) (hCpi := rejectCpiHandler)
    (linked := []) vBoundsWd

theorem wdMem : vWdS0.mem = (serializeTx vChain0 vWdMetas [vWdOwn] vWdIx vVaultProg).mem := rfl

theorem wdNd (k : Fin 11) :
    (wdSpecs[k.1]'(by rw [wdSpecs, txAccSpecs_length]
                      exact k.2)).isDup = false := by
  have hAll : ∀ i : Fin 11, (wdSpecs[i.1]'(by rw [wdSpecs, txAccSpecs_length]
                                              exact i.2)).isDup = false := by decide +kernel
  exact hAll k

theorem wdCursor (k : Nat) (hk : k < 11) :
    AccountView.nextCursor (wdPtr k) vWdS0 = .ok (wdPtr (k + 1)) vWdS0 :=
  wdValid.nextCursor_at (by rw [wdSpecs, txAccSpecs_length]
                            exact hk)

def wdSpec (k : Fin 11) : SerializedAccSpec :=
  wdSpecs[k.1]'(by rw [wdSpecs, txAccSpecs_length]
                   exact k.2)

theorem wdSlotInfo (k : Fin 11) :
    vWdS0.readU8 (wdPtr k.1) = ABI.nonDupMarker ∧
    vWdS0.readU8 (wdPtr k.1 + ABI.accIsSignerOffset) = (wdSpec k).isSigner ∧
    vWdS0.readU8 (wdPtr k.1 + ABI.accIsWritableOffset) = (wdSpec k).isWritable ∧
    readPubkey vWdS0 (AccountView.keyPtr (wdPtr k.1)) = (wdSpec k).key ∧
    readPubkey vWdS0 (AccountView.ownerPtr (wdPtr k.1)) = (wdSpec k).owner ∧
    vWdS0.readU64 (wdPtr k.1 + ABI.accLamportsOffset) = (wdSpec k).lamports ∧
    vWdS0.readU64 (wdPtr k.1 + ABI.accDataLenOffset) = (wdSpec k).dataLen := by
  have h := wdValid.slotsValid k.1 (by rw [wdSpecs, txAccSpecs_length]
                                       exact k.2)
  rw [ValidAccSlot, wdNd k] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

private theorem readPubkey_with_cpi (s : SvmState) (hCpi : VerifyCpiHandler) (p : Ptr) :
    readPubkey { s with cpiHandler := hCpi } p = readPubkey s p := rfl

theorem wdPidVal : readPubkey vWdS0 wdPid = vVaultProg :=
  (readPubkey_with_cpi _ rejectCpiHandler wdPid).trans
    (serializeTx_progId_eq vChain0 vWdMetas [vWdOwn] vWdIx vVaultProg vBoundsWd)

theorem wdU32 (k : Fin 11) (off : Nat)
    (h : off + 4 ≤ (vChain0.acctOrEmpty (vWdMetas[k.1]'k.2).key).data.size) :
    vWdS0.readU32 (AccountView.dataPtr (wdPtr k.1) + UInt64.ofNat off) =
      byteArrayReadU32 (vChain0.acctOrEmpty (vWdMetas[k.1]'k.2).key).data off :=
  tx_data_u32 wdMem vBoundsWd k.2 (wdNd k) h

theorem wdU64 (k : Fin 11) (off : Nat)
    (h : off + 8 ≤ (vChain0.acctOrEmpty (vWdMetas[k.1]'k.2).key).data.size) :
    vWdS0.readU64 (AccountView.dataPtr (wdPtr k.1) + UInt64.ofNat off) =
      byteArrayReadU64 (vChain0.acctOrEmpty (vWdMetas[k.1]'k.2).key).data off :=
  tx_data_u64 wdMem vBoundsWd k.2 (wdNd k) h

theorem wdPub (k : Fin 11) (off : Nat)
    (h : off + 32 ≤ (vChain0.acctOrEmpty (vWdMetas[k.1]'k.2).key).data.size) :
    readPubkey vWdS0 (AccountView.dataPtr (wdPtr k.1) + UInt64.ofNat off) =
      byteArrayReadPubkey (vChain0.acctOrEmpty (vWdMetas[k.1]'k.2).key).data off :=
  tx_data_pubkey wdMem vBoundsWd k.2 (wdNd k) h

theorem wdIxOp : vWdS0.readU8 wdIxSlice.ptr = 3 := by
  have h := tx_ix_u8 wdMem vBoundsWd (off := 0) (by decide +kernel)
  have hz : UInt64.ofNat 0 = 0 := rfl
  rw [hz, u64_add_0] at h
  exact h.trans (by decide +kernel)

theorem wdIxBurn : vWdS0.readU64 (wdIxSlice.ptr + 1) = 1 :=
  (tx_ix_u64 wdMem vBoundsWd (off := 1) (by decide +kernel)).trans (by decide +kernel)

theorem wdLay : Lay wdAccs wdIxSlice := by
  refine ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩,
    by unfold spansDisjoint
       decide +kernel,
    by unfold spansDisjoint
       decide +kernel,
    by unfold spansDisjoint
       decide +kernel,
    by unfold spansDisjoint
       decide +kernel,
    by unfold spansDisjoint
       decide +kernel,
    by unfold spansDisjoint
       decide +kernel,
    by unfold spansDisjoint
       decide +kernel,
    by unfold spansDisjoint
       decide +kernel,
    by unfold spansDisjoint
       decide +kernel⟩

theorem wdFresh : FreshHyp wdAccs vWdS0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change readPubkey vWdS0 (AccountView.keyPtr (wdPtr 5)) =
      readPubkey vWdS0 (AccountView.dataPtr (wdPtr 0) + UInt64.ofNat 72)
    rw [(wdSlotInfo ⟨5, by decide⟩).2.2.2.1, wdPub ⟨0, by decide⟩ 72 (by decide +kernel)]
    decide +kernel
  · change readPubkey vWdS0 (AccountView.ownerPtr (wdPtr 5)) =
      readPubkey vWdS0 (AccountView.keyPtr (wdPtr 10))
    rw [(wdSlotInfo ⟨5, by decide⟩).2.2.2.2.1, (wdSlotInfo ⟨10, by decide⟩).2.2.2.1]
    decide +kernel
  · change vWdS0.readU64 (wdPtr 5 + ABI.accDataLenOffset) = PflOff.size
    rw [(wdSlotInfo ⟨5, by decide⟩).2.2.2.2.2.2]
    decide +kernel
  · change vWdS0.readU32 (AccountView.dataPtr (wdPtr 5) + UInt64.ofNat 0) = MAGIC_PORTFOLIO
    rw [wdU32 ⟨5, by decide⟩ 0 (by decide +kernel)]
    decide +kernel
  · change vWdS0.readU64 (AccountView.dataPtr (wdPtr 5) + UInt64.ofNat 104) = 0
    rw [wdU64 ⟨5, by decide⟩ 104 (by decide +kernel)]
    decide +kernel
  · intro j hj
    have hj8 : j.toNat < 8 := hj
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
      rcases (show j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨
        j.toNat = 4 ∨ j.toNat = 5 ∨ j.toNat = 6 ∨ j.toNat = 7 by omega) with
        h | h | h | h | h | h | h | h
      · exact Or.inl (UInt64.toNat_inj.mp h)
      · exact Or.inr (Or.inl (UInt64.toNat_inj.mp h))
      · exact Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt64.toNat_inj.mp h)))))))
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      change vWdS0.readU8 (AccountView.dataPtr (wdPtr 5) + _ + _ + 0) = 0
      rw [u64_add_0, u64_add_assoc]
      exact (tx_data_u8 wdMem vBoundsWd (k := 5) (by decide) (wdNd ⟨5, by decide⟩)
        (by decide +kernel)).trans (by decide +kernel)

private theorem wd_bind_at {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s t : SvmState} {a : α} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, h]

private theorem wd_req (c : Bool) (e : UInt64) (s : SvmState) (hc : c = true) :
    SolanaM.require c e s = .ok () s := by
  simp only [SolanaM.require, hc, ↓reduceIte, SolanaM.pure]

theorem wdPre_ok :
    ∃ w, hwPre ACC_MEM_LO vWdS0 = hwNav wdAccs 11 wdIxSlice 10 w ∧
      MemStackOr vWdS0 w (fun _ => False) ∧ w.stackSp = STACK_MEM_HI - 40 := by
  have hPkEq (p q : Ptr) (h : readPubkey vWdS0 p = readPubkey vWdS0 q) :
      pubkeyEq p q vWdS0 = .ok true vWdS0 :=
    (pubkeyEq_ok_iff p q true vWdS0 vWdS0).mpr ⟨by simp [h], rfl⟩
  have hPkNe (p q : Ptr) (h : readPubkey vWdS0 p ≠ readPubkey vWdS0 q) :
      pubkeyEq p q vWdS0 = .ok false vWdS0 :=
    (pubkeyEq_ok_iff p q false vWdS0 vWdS0).mpr ⟨by simp [h], rfl⟩
  have hNd (k : Fin 11) : PercolatorVault.requireNonDup (wdPtr k.1) vWdS0 = .ok () vWdS0 :=
    (AccountView.requireNonDup_ok_iff ..).mpr ⟨(wdSlotInfo k).1, rfl⟩
  have hCheckV : checkPvVault (wdPtr 0) wdPid vWdS0 = .ok () vWdS0 := by
    unfold checkPvVault
    rw [wd_bind_at (hPkEq _ _ (by rw [(wdSlotInfo ⟨0, by decide⟩).2.2.2.2.1, wdPidVal]
                                  decide +kernel)), wd_bind_at (wd_req true _ _ rfl)]
    rw [wd_bind_at (show AccountView.dataLen (wdPtr 0) vWdS0 = .ok PvOff.size vWdS0 from by
      change SvmStep.ok (vWdS0.readU64 (wdPtr 0 + ABI.accDataLenOffset)) vWdS0 = _
      rw [(wdSlotInfo ⟨0, by decide⟩).2.2.2.2.2.2]
      exact congrArg (SvmStep.ok · vWdS0) (by decide +kernel)),
      wd_bind_at (wd_req _ _ _ (by decide))]
    rw [wd_bind_at (show loadU32 (AccountView.dataPtr (wdPtr 0)) PvOff.magic vWdS0 =
        .ok MAGIC_PVAULT vWdS0 from by
      change SvmStep.ok (vWdS0.readU32 (AccountView.dataPtr (wdPtr 0) + UInt64.ofNat 0)) vWdS0 = _
      rw [wdU32 ⟨0, by decide⟩ 0 (by decide +kernel)]
      exact congrArg (SvmStep.ok · vWdS0) (by decide +kernel))]
    exact wd_req _ _ _ (by decide)
  have hTok : checkSplTokenProg (wdPtr 9) vWdS0 = .ok () vWdS0 :=
    (Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff (wdPtr 9) PErr.invalidTokenProg vWdS0 vWdS0).mpr
      ⟨rfl, Or.inl (by change readPubkey vWdS0 (AccountView.keyPtr (wdPtr 9)) = splTokenProgId
                       rw [(wdSlotInfo ⟨9, by decide⟩).2.2.2.1]
                       decide +kernel)⟩
  have hClk : ∃ w, PercolatorVault.getClockSlot vWdS0 = .ok 10 w ∧
      MemStackOr vWdS0 w (fun _ => False) ∧ w.stackSp = STACK_MEM_HI - 40 := by
    unfold PercolatorVault.getClockSlot
    have hAlloc : stackAlloc 40 vWdS0 = .ok (STACK_MEM_HI - 40) { vWdS0 with stackSp := STACK_MEM_HI - 40 } :=
      rfl
    rw [wd_bind_at hAlloc]
    obtain ⟨rc, w, hExec, hRc0, hSpW, hSlotR, _⟩ := fwd_getClock (STACK_MEM_HI - 40)
      { vWdS0 with stackSp := STACK_MEM_HI - 40 } (by decide) (by decide) (by decide)
    subst hRc0
    have hRun : sysGetClock (STACK_MEM_HI - 40) { vWdS0 with stackSp := STACK_MEM_HI - 40 } = .ok 0 w :=
      hExec.run
    rw [wd_bind_at hRun, wd_bind_at (wd_req _ _ _ (by decide))]
    refine ⟨w, by change SvmStep.ok (w.readU64 (STACK_MEM_HI - 40 + 0)) w = .ok 10 w
                  rw [u64_add_0, hSlotR]
                  rfl, hExec.mem, hSpW⟩
  obtain ⟨w, hClkRun, hFrW, hSpW⟩ := hClk
  refine ⟨w, ?_, hFrW, hSpW⟩
  unfold hwPre
  have hLen11 : UInt64.ofNat wdSpecs.length = 11 := by decide +kernel
  have hParse : Input.parseIxOnly ACC_MEM_LO vWdS0 = .ok (11, wdPtr 0, wdIxSlice, wdPid) vWdS0 := by
    have hp := wdValid.parseIxOnly_valid
    rw [hLen11] at hp
    exact hp
  rw [wd_bind_at hParse]
  dsimp only
  rw [wd_bind_at (wd_req _ _ _ (by decide)),
    wd_bind_at (wdCursor 0 (by decide)), wd_bind_at (wdCursor 1 (by decide)),
    wd_bind_at (wdCursor 2 (by decide)), wd_bind_at (wdCursor 3 (by decide)),
    wd_bind_at (wdCursor 4 (by decide)), wd_bind_at (wdCursor 5 (by decide)),
    wd_bind_at (wdCursor 6 (by decide)), wd_bind_at (wdCursor 7 (by decide)),
    wd_bind_at (wdCursor 8 (by decide)), wd_bind_at (wdCursor 9 (by decide)),
    wd_bind_at (hNd ⟨0, by decide⟩), wd_bind_at (hNd ⟨1, by decide⟩),
    wd_bind_at (hNd ⟨2, by decide⟩), wd_bind_at (hNd ⟨3, by decide⟩),
    wd_bind_at (hNd ⟨4, by decide⟩), wd_bind_at (hNd ⟨5, by decide⟩),
    wd_bind_at (hNd ⟨6, by decide⟩), wd_bind_at (hNd ⟨7, by decide⟩),
    wd_bind_at (hNd ⟨8, by decide⟩), wd_bind_at (hNd ⟨9, by decide⟩),
    wd_bind_at (hNd ⟨10, by decide⟩)]
  rw [wd_bind_at (show AccountView.isSigner (wdPtr 2) vWdS0 = .ok true vWdS0 from by
    change SvmStep.ok (vWdS0.readU8 (wdPtr 2 + ABI.accIsSignerOffset) != 0) vWdS0 = _
    rw [(wdSlotInfo ⟨2, by decide⟩).2.1]
    exact congrArg (SvmStep.ok · vWdS0) (by decide +kernel)), wd_bind_at (wd_req true _ _ rfl)]
  rw [wd_bind_at (show AccountView.isWritable (wdPtr 0) vWdS0 = .ok true vWdS0 from by
    change SvmStep.ok (vWdS0.readU8 (wdPtr 0 + ABI.accIsWritableOffset) != 0) vWdS0 = _
    rw [(wdSlotInfo ⟨0, by decide⟩).2.2.1]
    exact congrArg (SvmStep.ok · vWdS0) (by decide +kernel)), wd_bind_at (wd_req true _ _ rfl)]
  rw [wd_bind_at (show AccountView.isWritable (wdPtr 1) vWdS0 = .ok true vWdS0 from by
    change SvmStep.ok (vWdS0.readU8 (wdPtr 1 + ABI.accIsWritableOffset) != 0) vWdS0 = _
    rw [(wdSlotInfo ⟨1, by decide⟩).2.2.1]
    exact congrArg (SvmStep.ok · vWdS0) (by decide +kernel)), wd_bind_at (wd_req true _ _ rfl)]
  rw [wd_bind_at (show AccountView.isWritable (wdPtr 2) vWdS0 = .ok true vWdS0 from by
    change SvmStep.ok (vWdS0.readU8 (wdPtr 2 + ABI.accIsWritableOffset) != 0) vWdS0 = _
    rw [(wdSlotInfo ⟨2, by decide⟩).2.2.1]
    exact congrArg (SvmStep.ok · vWdS0) (by decide +kernel)), wd_bind_at (wd_req true _ _ rfl)]
  rw [wd_bind_at (hPkNe _ _ (by rw [(wdSlotInfo ⟨1, by decide⟩).2.2.2.1, (wdSlotInfo ⟨2, by decide⟩).2.2.2.1]
                                decide +kernel)), wd_bind_at (wd_req (!false) _ _ rfl), wd_bind_at hCheckV]
  rw [wd_bind_at (hPkEq _ _ (by rw [(wdSlotInfo ⟨10, by decide⟩).2.2.2.1]
                                change _ = readPubkey vWdS0 (AccountView.dataPtr (wdPtr 0) + UInt64.ofNat 8)
                                rw [wdPub ⟨0, by decide⟩ 8 (by decide +kernel)]
                                decide +kernel)), wd_bind_at (wd_req true _ _ rfl)]
  rw [wd_bind_at (hPkEq _ _ (by rw [(wdSlotInfo ⟨4, by decide⟩).2.2.2.1]
                                change _ = readPubkey vWdS0 (AccountView.dataPtr (wdPtr 0) + UInt64.ofNat 40)
                                rw [wdPub ⟨0, by decide⟩ 40 (by decide +kernel)]
                                decide +kernel)), wd_bind_at (wd_req true _ _ rfl), wd_bind_at hTok]
  rw [wd_bind_at (hPkEq _ _ (by rw [(wdSlotInfo ⟨1, by decide⟩).2.2.2.2.1, wdPidVal]
                                decide +kernel)), wd_bind_at (wd_req true _ _ rfl)]
  rw [wd_bind_at (show AccountView.dataLen (wdPtr 1) vWdS0 = .ok PvRecOff.size vWdS0 from by
    change SvmStep.ok (vWdS0.readU64 (wdPtr 1 + ABI.accDataLenOffset)) vWdS0 = _
    rw [(wdSlotInfo ⟨1, by decide⟩).2.2.2.2.2.2]
    exact congrArg (SvmStep.ok · vWdS0) (by decide +kernel)), wd_bind_at (wd_req _ _ _ (by decide))]
  rw [wd_bind_at (show loadU32 (AccountView.dataPtr (wdPtr 1)) PvRecOff.magic vWdS0 =
      .ok MAGIC_PVREC vWdS0 from by
    change SvmStep.ok (vWdS0.readU32 (AccountView.dataPtr (wdPtr 1) + UInt64.ofNat 0)) vWdS0 = _
    rw [wdU32 ⟨1, by decide⟩ 0 (by decide +kernel)]
    exact congrArg (SvmStep.ok · vWdS0) (by decide +kernel)), wd_bind_at (wd_req _ _ _ (by decide))]
  rw [wd_bind_at (hPkEq _ _ (by change readPubkey vWdS0 (AccountView.dataPtr (wdPtr 1) + UInt64.ofNat 8) = _
                                rw [wdPub ⟨1, by decide⟩ 8 (by decide +kernel), (wdSlotInfo ⟨0, by decide⟩).2.2.2.1]
                                decide +kernel)), wd_bind_at (wd_req true _ _ rfl)]
  rw [wd_bind_at (hPkEq _ _ (by change readPubkey vWdS0 (AccountView.dataPtr (wdPtr 1) + UInt64.ofNat 40) = _
                                rw [wdPub ⟨1, by decide⟩ 40 (by decide +kernel), (wdSlotInfo ⟨2, by decide⟩).2.2.2.1]
                                decide +kernel)), wd_bind_at (wd_req true _ _ rfl), wd_bind_at hClkRun]
  rfl

end Percolator.Verify.TypedVaultQueueNiWdPre

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiWdPre."
