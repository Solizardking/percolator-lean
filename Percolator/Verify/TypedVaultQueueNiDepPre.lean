import Percolator.Verify.TypedVaultQueueNiFixture
import Percolator.Verify.TypedVaultWithdrawExists
import Percolator.Verify.TypedVaultDepositNavPost
import LeanSVM.Verify.Hygiene

/-! # Concrete Op 2 (`DepositVault`) Linked-CPI Prefix Execution Witness -/

namespace Percolator.Verify.TypedVaultQueueNiDepPre

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.TxForward
open Percolator PercolatorVault
open Percolator.Verify.TypedVaultDepositNoDilution Percolator.Verify.TypedVaultDepositNavPost
open Percolator.Verify.TypedVaultWithdrawExists
open Percolator.Verify.TypedVaultQueueNiReadback
open Percolator.Verify.TypedVaultQueueNiFixture

def depSpecs : List SerializedAccSpec := txAccSpecs vChain0 vDepMetas [vOtherOwn]
def depPtr (k : Nat) : AccountView := accPtr ACC_MEM_LO depSpecs k
def depIxSlice : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO depSpecs + 8, 9⟩
def depPid : Ptr := afterAccsPtr ACC_MEM_LO depSpecs + 8 + 9

theorem depValid : ValidSerializedInput vDepS0 ACC_MEM_LO depSpecs 9 :=
  serializeTxWithLinkedCpi_valid_input (progId := vVaultProg) (hCpi := vDepCpi)
    (linked := [pubkeyToBytes vPercProg]) vBoundsDep

theorem depMem : vDepS0.mem = (serializeTx vChain0 vDepMetas [vOtherOwn] vDepIx vVaultProg).mem := rfl

theorem depNd (k : Fin 10) :
    (depSpecs[k.1]'(by rw [depSpecs, txAccSpecs_length]
                       exact k.2)).isDup = false := by
  have hAll : ∀ i : Fin 10, (depSpecs[i.1]'(by rw [depSpecs, txAccSpecs_length]
                                               exact i.2)).isDup = false := by decide +kernel
  exact hAll k

def depSpec (k : Fin 10) : SerializedAccSpec :=
  depSpecs[k.1]'(by rw [depSpecs, txAccSpecs_length]
                    exact k.2)

theorem depCursor (k : Nat) (hk : k < 10) :
    AccountView.nextCursor (depPtr k) vDepS0 = .ok (depPtr (k + 1)) vDepS0 :=
  depValid.nextCursor_at (by rw [depSpecs, txAccSpecs_length]
                             exact hk)

theorem depSlotInfo (k : Fin 10) :
    vDepS0.readU8 (depPtr k.1) = ABI.nonDupMarker ∧
    vDepS0.readU8 (depPtr k.1 + ABI.accIsSignerOffset) = (depSpec k).isSigner ∧
    vDepS0.readU8 (depPtr k.1 + ABI.accIsWritableOffset) = (depSpec k).isWritable ∧
    readPubkey vDepS0 (AccountView.keyPtr (depPtr k.1)) = (depSpec k).key ∧
    readPubkey vDepS0 (AccountView.ownerPtr (depPtr k.1)) = (depSpec k).owner ∧
    vDepS0.readU64 (depPtr k.1 + ABI.accLamportsOffset) = (depSpec k).lamports ∧
    vDepS0.readU64 (depPtr k.1 + ABI.accDataLenOffset) = (depSpec k).dataLen := by
  have h := depValid.slotsValid k.1 (by rw [depSpecs, txAccSpecs_length]
                                        exact k.2)
  rw [ValidAccSlot, depNd k] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

private theorem readPubkey_linked (s : SvmState) (hCpi : VerifyCpiHandler) (l : List (List UInt8))
    (p : Ptr) : readPubkey { { s with cpiHandler := hCpi } with linkedCalleeProgs := l } p =
      readPubkey s p := rfl

theorem depPidVal : readPubkey vDepS0 depPid = vVaultProg :=
  (readPubkey_linked _ vDepCpi [pubkeyToBytes vPercProg] depPid).trans
    (serializeTx_progId_eq vChain0 vDepMetas [vOtherOwn] vDepIx vVaultProg vBoundsDep)

theorem depU8 (k : Fin 10) (off : Nat)
    (h : off < (vChain0.acctOrEmpty (vDepMetas[k.1]'k.2).key).data.size) :
    vDepS0.readU8 (AccountView.dataPtr (depPtr k.1) + UInt64.ofNat off) =
      byteArrayRead (vChain0.acctOrEmpty (vDepMetas[k.1]'k.2).key).data off :=
  tx_data_u8 depMem vBoundsDep k.2 (depNd k) h

theorem depU32 (k : Fin 10) (off : Nat)
    (h : off + 4 ≤ (vChain0.acctOrEmpty (vDepMetas[k.1]'k.2).key).data.size) :
    vDepS0.readU32 (AccountView.dataPtr (depPtr k.1) + UInt64.ofNat off) =
      byteArrayReadU32 (vChain0.acctOrEmpty (vDepMetas[k.1]'k.2).key).data off :=
  tx_data_u32 depMem vBoundsDep k.2 (depNd k) h

theorem depU64 (k : Fin 10) (off : Nat)
    (h : off + 8 ≤ (vChain0.acctOrEmpty (vDepMetas[k.1]'k.2).key).data.size) :
    vDepS0.readU64 (AccountView.dataPtr (depPtr k.1) + UInt64.ofNat off) =
      byteArrayReadU64 (vChain0.acctOrEmpty (vDepMetas[k.1]'k.2).key).data off :=
  tx_data_u64 depMem vBoundsDep k.2 (depNd k) h

theorem depPub (k : Fin 10) (off : Nat)
    (h : off + 32 ≤ (vChain0.acctOrEmpty (vDepMetas[k.1]'k.2).key).data.size) :
    readPubkey vDepS0 (AccountView.dataPtr (depPtr k.1) + UInt64.ofNat off) =
      byteArrayReadPubkey (vChain0.acctOrEmpty (vDepMetas[k.1]'k.2).key).data off :=
  tx_data_pubkey depMem vBoundsDep k.2 (depNd k) h

theorem depIxOp : vDepS0.readU8 (depIxSlice.ptr + 0) = 2 :=
  (tx_ix_u8 depMem vBoundsDep (off := 0) (by decide +kernel)).trans (by decide +kernel)

theorem depIxAmt : vDepS0.readU64 (depIxSlice.ptr + 1) = 1000 :=
  (tx_ix_u64 depMem vBoundsDep (off := 1) (by decide +kernel)).trans (by decide +kernel)

def depBundle : TxSlotBundle vChain0 vDepMetas [vOtherOwn] vDepIx vVaultProg 10 :=
  ⟨vBoundsDep, by decide, fun _ => true, fun k => by
    have h := depNd k
    simp [depSpecs] at h
    simp [h]⟩

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s t : SvmState} {a : α} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, h]

private theorem req_ok (c : Bool) (e : UInt64) (s : SvmState) (hc : c = true) :
    SolanaM.require c e s = .ok () s := by
  simp only [SolanaM.require, hc, ↓reduceIte, SolanaM.pure]

private theorem depSpDisj {a b wa wb : UInt64}
    (h : a.toNat + wa.toNat ≤ b.toNat ∨ b.toNat + wb.toNat ≤ a.toNat) : spansDisjoint a wa b wb := h

theorem depReadLayout : DepositReadLayout vDepS0 (depPtr 0) (depPtr 1) (depPtr 5) :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩,
   ⟨by decide +kernel, by decide +kernel⟩, depSpDisj (by decide +kernel),
   depSpDisj (by decide +kernel), depSpDisj (by decide +kernel),
   by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem stk_rd {s t : SvmState} (fr : MemStackOr s t (fun _ => False)) :
    (∀ p, inAccMem p 8 → t.readU64 p = s.readU64 p) ∧
    (∀ p, inAccMem p 4 → t.readU32 p = s.readU32 p) ∧
    (∀ p, inAccMem p 32 → readPubkey t p = readPubkey s p) :=
  ⟨fun _ hp => readU64_outside_writes fr hp (fun _ _ h => h),
   fun _ hp => readU32_eq_of_memEqRange (Nat.le_of_lt hp.2) (fun _ hx => fr _ (fun h => h.elim (fun hL => by
     unfold inSpan at hx
     have := hp.1
     omega) False.elim)),
   fun _ hp => readPubkey_eq_of_memEqRange (Nat.le_of_lt hp.2) (fun _ hx => fr _ (fun h => h.elim (fun hL => by
     unfold inSpan at hx
     have := hp.1
     omega) False.elim))⟩

theorem depLegInact (j : UInt64) (hj : j.toNat < 8) :
    vDepS0.readU8 (AccountView.dataPtr (depPtr 5) + PflOff.headerSize + j * PflOff.legStride +
      LegOff.active) = 0 ∧
    STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (depPtr 5) + PflOff.headerSize + j * PflOff.legStride +
      LegOff.active).toNat := by
  have hAll : ∀ i : Fin 8,
      byteArrayRead (vChain0.acctOrEmpty (vDepMetas[5]'(by decide)).key).data (144 + i.1 * 104) = 0 ∧
      AccountView.dataPtr (depPtr 5) + PflOff.headerSize + UInt64.ofNat i.1 * PflOff.legStride +
        LegOff.active = AccountView.dataPtr (depPtr 5) + UInt64.ofNat (144 + i.1 * 104) ∧
      STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (depPtr 5) + UInt64.ofNat (144 + i.1 * 104)).toNat := by
    decide +kernel
  have hJ : j = UInt64.ofNat j.toNat := by simp
  have hI := hAll ⟨j.toNat, hj⟩
  rw [hJ, hI.2.1]
  exact ⟨(depU8 ⟨5, by decide⟩ (144 + j.toNat * 104) (by
    change 144 + j.toNat * 104 < (vChain0.acctOrEmpty vPflKey).data.size
    have hSz : (vChain0.acctOrEmpty vPflKey).data.size = 976 := by decide +kernel
    omega)).trans hI.1, hI.2.2⟩

theorem depPricingTrace :
    ∃ T : DepositPricingTrace ACC_MEM_LO vDepS0,
      T.vault = depPtr 0 ∧ T.receipt = depPtr 1 ∧ T.depositor = depPtr 2 ∧ T.token = depPtr 3 ∧
      T.dex = depPtr 4 ∧ T.pfl = depPtr 5 ∧ T.mint = depPtr 6 ∧ T.dexVault = depPtr 7 ∧
      T.tokProg = depPtr 8 ∧ T.perc = depPtr 9 ∧ T.ix = depIxSlice ∧
      T.nMkts = 0 ∧ T.slot = 10 ∧ T.nav = 1000 ∧ T.aligned.stackSp = STACK_MEM_HI - 64 ∧
      MemStackOr vDepS0 T.aligned (fun _ => False) ∧ Plain vDepS0 T.aligned := by
  have hPkEq (p q : Ptr) (h : readPubkey vDepS0 p = readPubkey vDepS0 q) :
      pubkeyEq p q vDepS0 = .ok true vDepS0 :=
    (pubkeyEq_ok_iff p q true vDepS0 vDepS0).mpr ⟨by simp [h], rfl⟩
  have hParse : Input.parseIxOnly ACC_MEM_LO vDepS0 = .ok (10, depPtr 0, depIxSlice, depPid) vDepS0 := by
    have hp := depValid.parseIxOnly_valid
    rw [show UInt64.ofNat depSpecs.length = 10 from by decide +kernel] at hp
    exact hp
  have hRecMag : vDepS0.readU32 (AccountView.dataPtr (depPtr 1) + PvRecOff.magic) = MAGIC_PVREC :=
    (depU32 ⟨1, by decide⟩ 0 (by decide +kernel)).trans (by decide +kernel)
  have hRecBranch : depositReceiptBranch (depPtr 0) (depPtr 1) (depPtr 2)
      (vDepS0.readU32 (AccountView.dataPtr (depPtr 1) + PvRecOff.magic)) vDepS0 = .ok () vDepS0 := by
    unfold depositReceiptBranch
    rw [hRecMag, ite_eq_right (by decide : ¬ (MAGIC_PVREC == 0) = true),
        bind_ok (req_ok _ _ _ (by decide)),
        bind_ok (hPkEq _ _ (by
          change readPubkey vDepS0 (AccountView.dataPtr (depPtr 1) + UInt64.ofNat 8) = _
          rw [depPub ⟨1, by decide⟩ 8 (by decide +kernel), (depSlotInfo ⟨0, by decide⟩).2.2.2.1]
          decide +kernel)),
        bind_ok (req_ok true _ _ rfl),
        bind_ok (hPkEq _ _ (by
          change readPubkey vDepS0 (AccountView.dataPtr (depPtr 1) + UInt64.ofNat 40) = _
          rw [depPub ⟨1, by decide⟩ 40 (by decide +kernel), (depSlotInfo ⟨2, by decide⟩).2.2.2.1]
          decide +kernel))]
    exact req_ok true _ _ rfl
  obtain ⟨rc, tClk, hClkExec, hRc0, hSpClk, hSlotClk, _⟩ := fwd_getClock (STACK_MEM_HI - 40)
    { vDepS0 with stackSp := STACK_MEM_HI - 40 } (by decide) (by decide) (by decide)
  subst hRc0
  have hClkRun : PercolatorVault.getClockSlot vDepS0 = .ok 10 tClk := by
    unfold PercolatorVault.getClockSlot
    rw [bind_ok (show stackAlloc 40 vDepS0 = .ok (STACK_MEM_HI - 40)
          { vDepS0 with stackSp := STACK_MEM_HI - 40 } from rfl),
        bind_ok (show sysGetClock (STACK_MEM_HI - 40) { vDepS0 with stackSp := STACK_MEM_HI - 40 } =
          .ok 0 tClk from hClkExec.run),
        bind_ok (req_ok _ _ _ (by decide))]
    change SvmStep.ok (tClk.readU64 (STACK_MEM_HI - 40 + 0)) tClk = .ok 10 tClk
    rw [u64_add_0, hSlotClk]
    rfl
  have hFrClk : MemStackOr vDepS0 tClk (fun _ => False) := hClkExec.mem
  obtain ⟨hCR64, _, hCRPk⟩ := stk_rd hFrClk
  have hCntRun : pvDepositMktCount (AccountView.dataPtr (depPtr 0)) (depPtr 5) 10 tClk = .ok 0 tClk := by
    unfold pvDepositMktCount
    have hK5 := hCRPk (AccountView.keyPtr (depPtr 5)) ⟨by decide +kernel, by decide +kernel⟩
    have hK0 := hCRPk (AccountView.dataPtr (depPtr 0) + PvOff.vaultPortfolio) ⟨by decide +kernel, by decide +kernel⟩
    have hL5 := hCR64 (depPtr 5 + ABI.accDataLenOffset) ⟨by decide +kernel, by decide +kernel⟩
    have hI5 := hCR64 (AccountView.dataPtr (depPtr 5) + PflOff.totalIm) ⟨by decide +kernel, by decide +kernel⟩
    have hI0 : vDepS0.readU64 (AccountView.dataPtr (depPtr 5) + PflOff.totalIm) = 0 := by
      change vDepS0.readU64 (AccountView.dataPtr (depPtr 5) + UInt64.ofNat 104) = 0
      exact (depU64 ⟨5, by decide⟩ 104 (by decide +kernel)).trans (by decide +kernel)
    have hEq50 : readPubkey tClk (AccountView.keyPtr (depPtr 5)) =
        readPubkey tClk (AccountView.dataPtr (depPtr 0) + PvOff.vaultPortfolio) := by
      rw [hK5, hK0, (depSlotInfo ⟨5, by decide⟩).2.2.2.1]
      change _ = readPubkey vDepS0 (AccountView.dataPtr (depPtr 0) + UInt64.ofNat 72)
      rw [depPub ⟨0, by decide⟩ 72 (by decide +kernel)]
      decide +kernel
    rw [bind_ok ((pubkeyEq_ok_iff _ _ true tClk tClk).mpr ⟨by simp [hEq50], rfl⟩),
        bind_ok (req_ok true _ _ rfl),
        bind_ok (show AccountView.dataLen (depPtr 5) tClk = .ok PflOff.size tClk from by
          change SvmStep.ok (tClk.readU64 _) tClk = _
          rw [hL5, (depSlotInfo ⟨5, by decide⟩).2.2.2.2.2.2]
          exact congrArg (SvmStep.ok · tClk) (by decide +kernel)),
        bind_ok (req_ok _ _ _ (by decide)),
        bind_ok (show loadU64 (AccountView.dataPtr (depPtr 5)) PflOff.totalIm tClk = .ok 0 tClk from
          congrArg (SvmStep.ok · tClk) (hI5.trans hI0))]
    rfl
  obtain ⟨tCtx0, hAlloc24, hFrC0, hSpC0, hP0⟩ : ∃ t, stackAlloc 24 tClk = .ok (STACK_MEM_HI - 64) t ∧
      MemStackOr tClk t (fun _ => False) ∧ t.stackSp = STACK_MEM_HI - 64 ∧ Plain tClk t := by
    refine ⟨{ tClk with stackSp := STACK_MEM_HI - 64 }, ?_, fun _ _ => rfl, rfl, ⟨_, _, rfl⟩⟩
    unfold stackAlloc rawStackAlloc
    rw [hSpClk]
    rfl
  obtain ⟨tC1, hSC1, hFC1, hSpC1, hP1⟩ := stk_store tCtx0 (STACK_MEM_HI - 64) 0 0 (by decide)
  obtain ⟨tC2, hSC2, hFC2, hSpC2, hP2⟩ := stk_store tC1 (STACK_MEM_HI - 64) 8 (depPtr 9).keyPtr (by decide)
  obtain ⟨tCtx, hSC3, hFC3, hSpCtx, hP3⟩ := stk_store tC2 (STACK_MEM_HI - 64) 16 0 (by decide)
  have hCtxRun : Percolator.Verify.TypedVaultAmmRewards.pvNavCtx 0 (depPtr 9) tClk =
      .ok (STACK_MEM_HI - 64) tCtx := by
    unfold Percolator.Verify.TypedVaultAmmRewards.pvNavCtx Percolator.Verify.TypedVaultAmmRewards.withNavCtx
    rw [ite_eq_right (by decide : ¬ ((0 : UInt64) > 0)),
        bind_ok (show (Pure.pure (0 : UInt64) : SolanaM UInt64) tClk = .ok 0 tClk from rfl)]
    dsimp only
    rw [bind_ok hAlloc24, bind_ok hSC1, bind_ok hSC2, bind_ok hSC3]
    rfl
  have hFrCtx : MemStackOr vDepS0 tCtx (fun _ => False) :=
    hFrClk.trans_same ((hFrC0.trans_same hFC1).trans_same (hFC2.trans_same hFC3))
  obtain ⟨hR64, hR32, hRPk⟩ := stk_rd hFrCtx
  have hCapCtx : tCtx.readU64 (AccountView.dataPtr (depPtr 5) + PflOff.capital) = 1000 :=
    (hR64 _ ⟨by decide +kernel, by decide +kernel⟩).trans
      ((depU64 ⟨5, by decide⟩ 88 (by decide +kernel)).trans (by decide +kernel))
  have hLmmCtx : tCtx.readU64 (AccountView.dataPtr (depPtr 5) + PflOff.totalLockedMm) = 0 :=
    (hR64 _ ⟨by decide +kernel, by decide +kernel⟩).trans
      ((depU64 ⟨5, by decide⟩ 16 (by decide +kernel)).trans (by decide +kernel))
  have hNavRun : loadFreshPvNav (AccountView.dataPtr (depPtr 0)) (depPtr 5) (depPtr 9)
      (STACK_MEM_HI - 64) 10 1 tCtx = .ok (1000, 1000) tCtx := by
    have h := fresh_flat (AccountView.dataPtr (depPtr 0)) (STACK_MEM_HI - 64) 10 (depPtr 5) (depPtr 9)
      1 tCtx
      (by rw [hRPk _ ⟨by decide +kernel, by decide +kernel⟩, hRPk _ ⟨by decide +kernel, by decide +kernel⟩,
            (depSlotInfo ⟨5, by decide⟩).2.2.2.1]
          change _ = readPubkey vDepS0 (AccountView.dataPtr (depPtr 0) + UInt64.ofNat 72)
          rw [depPub ⟨0, by decide⟩ 72 (by decide +kernel)]
          decide +kernel)
      (by rw [hRPk _ ⟨by decide +kernel, by decide +kernel⟩, hRPk _ ⟨by decide +kernel, by decide +kernel⟩,
            (depSlotInfo ⟨5, by decide⟩).2.2.2.2.1, (depSlotInfo ⟨9, by decide⟩).2.2.2.1]
          decide +kernel)
      (by rw [hR64 _ ⟨by decide +kernel, by decide +kernel⟩, (depSlotInfo ⟨5, by decide⟩).2.2.2.2.2.2]
          decide +kernel)
      (by rw [hR32 _ ⟨by decide +kernel, by decide +kernel⟩]
          change vDepS0.readU32 (AccountView.dataPtr (depPtr 5) + UInt64.ofNat 0) = MAGIC_PORTFOLIO
          rw [depU32 ⟨5, by decide⟩ 0 (by decide +kernel)]
          decide +kernel)
      (fun j hj => by
        have hL := depLegInact j hj
        exact (hFrCtx _ (fun h => h.elim (fun hLo => by omega) False.elim)).trans hL.1)
      (by rw [hCapCtx, hLmmCtx]
          decide)
    rw [hCapCtx, hLmmCtx] at h
    exact h
  have hSpotRun : pvCheckDepositSpotAligned (AccountView.dataPtr (depPtr 0)) (depPtr 5) (depPtr 9)
      (STACK_MEM_HI - 64) false tCtx = .ok () tCtx := by
    unfold pvCheckDepositSpotAligned
    have hImCtx : tCtx.readU64 (AccountView.dataPtr (depPtr 5) + PflOff.totalIm) = 0 :=
      (hR64 _ ⟨by decide +kernel, by decide +kernel⟩).trans
        ((depU64 ⟨5, by decide⟩ 104 (by decide +kernel)).trans (by decide +kernel))
    simp only [loadU64, rawLoadU64, hImCtx, Bind.bind, SolanaM.bind, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, Pure.pure, SolanaM.pure]
  have hClkP : Plain vDepS0 tClk :=
    Plain.trans ⟨_, _, rfl⟩ ((PlainM.sysClock (STACK_MEM_HI - 40) _ _ _ (Nat.zero_le _) hClkExec.run)).1
  exact ⟨⟨10, depPtr 0, depIxSlice, depPid, depPtr 1, depPtr 5, depPtr 9, depPtr 2, depPtr 3,
      depPtr 4, depPtr 6, depPtr 7, depPtr 8, STACK_MEM_HI - 64, 0, 10, 1000,
      vDepS0, tClk, tClk, tCtx, tCtx, tCtx,
      hParse, depCursor 0 (by decide), depCursor 1 (by decide), depCursor 2 (by decide),
      depCursor 3 (by decide), depCursor 4 (by decide), depCursor 5 (by decide),
      depCursor 6 (by decide), depCursor 7 (by decide), depCursor 8 (by decide),
      hRecBranch, hClkRun, hCntRun, hCtxRun, hNavRun, hSpotRun⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hSpCtx.trans (hSpC2.trans (hSpC1.trans hSpC0)), hFrCtx,
    hClkP.trans ((hP0.trans hP1).trans (hP2.trans hP3))⟩

end Percolator.Verify.TypedVaultQueueNiDepPre

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiDepPre."
