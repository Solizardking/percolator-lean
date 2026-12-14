import Percolator.Verify.TypedInsDelayedExitCommonSlots
import LeanSVM.Verify.Hygiene

/-!
# Shared Withdraw Hypotheses Part 1: `Parsed10`, `WdGuards`, Reads & Caller Privs (Issue #148)

Proves `Parsed10`, `WdGuards`, scalar reads, `CallerAccount`, `accCallerWritable`, `poolPda`,
and `poolOffCurve` algebraically from `FixtureWdInputs` (zero `decide +kernel` on `serializeMem`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitCommonWd1

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
  LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedInsWithdrawExists Percolator.Verify.TypedCoreCpiDischarge
  Percolator.Verify.TypedInsCpiForward Percolator.Verify.TypedInsDelayedExitFixture
  Percolator.Verify.TypedInsDelayedExitTxGeom Percolator.Verify.TypedInsDelayedExitCommonBytes
  Percolator.Verify.TypedInsDelayedExitCommonSlots

theorem common_wd_part1 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {recKey ownerKey destKey : Pubkey} {recData : ByteArray}
    {insCash totSh dexIns dexVlt destBal vltSplBal burn payout : UInt64} {s : SvmState}
    (I : FixtureWdInputs c metas sg ix recKey ownerKey destKey recData
      insCash totSh dexIns dexVlt destBal vltSplBal burn payout)
    (hMem : s.mem = (serializeTx c metas sg ix fModProg).mem)
    (hPriv : s.callerSlotPrivileges = (serializeTx c metas sg ix fModProg).callerSlotPrivileges)
    (hCid : s.callerProgramId = pubkeyToBytes fModProg) :
    let specs := txAccSpecs c metas sg
    let v := accPtr ACC_MEM_LO specs
    let ixS : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩
    let pid : Ptr := afterAccsPtr ACC_MEM_LO specs + 8 + 9
    Parsed10 s ACC_MEM_LO 10 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) pid ixS ∧
    WdGuards s (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) pid ixS ∧
    (s.mem ixS.ptr = 2 ∧ s.readU64 (ixS.ptr + 1) = burn ∧
      s.readU8 (AccountView.dataPtr (v 0) + InsPoolOff.poolKind) = 0 ∧
      s.readU64 (v 0 + ABI.accDataLenOffset) = 168 ∧
      s.readU64 (AccountView.dataPtr (v 0) + InsPoolOff.cooldownSlots) = 0 ∧
      s.readU64 (AccountView.dataPtr (v 0) + InsPoolOff.withdrawDelaySlots) = 2800 ∧
      s.readU64 (AccountView.dataPtr (v 0) + InsPoolOff.totalShares) = totSh ∧
      s.readU64 (AccountView.dataPtr (v 1) + InsRecOff.pendingWithdrawShares) =
        byteArrayReadU64 recData InsRecOff.pendingWithdrawShares.toNat ∧
      s.readU64 (AccountView.dataPtr (v 1) + InsRecOff.withdrawUnlockSlot) =
        byteArrayReadU64 recData InsRecOff.withdrawUnlockSlot.toNat ∧
      s.readU64 (AccountView.dataPtr (v 1) + InsRecOff.exitCapPayout) =
        byteArrayReadU64 recData InsRecOff.exitCapPayout.toNat ∧
      s.readU64 (AccountView.dataPtr (v 4) + MktOff.marketId) =
        s.readU64 (AccountView.dataPtr (v 0) + InsPoolOff.marketId) ∧
      s.readU64 (AccountView.dataPtr (v 4) + poolCashOff 0) = insCash ∧
      s.readU32 (AccountView.dataPtr (v 4) + MktOff.magic) = MAGIC_MARKET ∧
      readPubkey s (AccountView.ownerPtr (v 4)) = readPubkey s (AccountView.keyPtr (v 9)) ∧
      MktOff.size ≤ s.readU64 (v 4 + ABI.accDataLenOffset) ∧
      accKey s (v 9) = fCoreProg ∧ accKey s (v 0) = fInsPool ∧
      s.readU32 (AccountView.dataPtr (v 7) + 72) = 0) ∧
    ((∀ a ∈ [v 3, v 4, v 0, v 5, v 6, v 7, v 8], CallerAccount s a) ∧
      (s.readU8 (v 3 + ABI.accIsWritableOffset) != 0) = true ∧
      (s.readU8 (v 4 + ABI.accIsWritableOffset) != 0) = true ∧
      (s.readU8 (v 5 + ABI.accIsWritableOffset) != 0) = true ∧
      (s.readU8 (v 7 + ABI.accIsWritableOffset) != 0) = true ∧
      SplTokenSpecs.accCallerWritable s (v 3) = true ∧
      SplTokenSpecs.accCallerWritable s (v 4) = true ∧
      SplTokenSpecs.accCallerWritable s (v 5) = true ∧
      SplTokenSpecs.accCallerWritable s (v 7) = true ∧
      pdaDerive (insSeedBytes (poolTag 0) (readPubkey s (AccountView.keyPtr (v 4)))
        (s.readU64 (AccountView.dataPtr (v 0) + InsPoolOff.cooldownSlots))
        (s.readU64 (AccountView.dataPtr (v 0) + InsPoolOff.withdrawDelaySlots))
        (s.readU8 (AccountView.dataPtr (v 0) + InsPoolOff.bump))) s.callerProgramId =
        pubkeyToBytes (accKey s (v 0)) ∧
      ConcreteIsOffCurvePda (accKey s (v 0))) := by
  have hMLen := wd_metasLen I
  have hIxSz : ix.size = 9 := by
    rw [I.ixEq]
    rfl
  have hEq8 : ∀ p, s.readU8 p = (serializeTx c metas sg ix fModProg).readU8 p :=
    fun p => congrFun hMem p
  have hEqPk : ∀ p, readPubkey s p = readPubkey (serializeTx c metas sg ix fModProg) p :=
    fun p => congrArg (fun m => memReadPubkey m p) hMem
  have hPF := fPoolData_fields I.totShOk
  have hMF := fMktData_fields I.insCashOk
  have hVF := fTokData_fields (Or.inl rfl) I.vltSplOk
  have hWrt : ∀ (k : Nat) (hk : k < 10),
      (metas[k]'(hMLen.symm ▸ hk)).isWritable = true →
      (s.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k + ABI.accIsWritableOffset) != 0) =
        true := fun k hk hw =>
    bne_iff_ne.mpr (((serializeTx_slot_accIsWritable c metas sg ix fModProg I.bounds
      (hMLen.symm ▸ hk) (wd_ndAll I k (hMLen.symm ▸ hk))).mpr
      (List.any_eq_true.mpr ⟨metas[k]'(hMLen.symm ▸ hk), List.getElem_mem _, by simp [hw]⟩)) ∘
      fun h => (hEq8 _).symm.trans h)
  have hCW : ∀ (k : Nat) (hk : k < 10),
      (metas[k]'(hMLen.symm ▸ hk)).isWritable = true →
      SplTokenSpecs.accCallerWritable s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) = true :=
    fun k hk hw =>
      (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c metas sg ix fModProg I.bounds hPriv
        (j := k) (by omega) (wd_ndAll I k (hMLen.symm ▸ hk))).mpr
        (List.any_eq_true.mpr ⟨metas[k]'(hMLen.symm ▸ hk), List.getElem_mem _, by simp [hw]⟩)
  have hK0 : accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) = fInsPool :=
    (wd_slotKey I hMem 0 (by decide)).trans (by simp [I.metasEq])
  have hK2 : accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 2) = ownerKey :=
    (wd_slotKey I hMem 2 (by decide)).trans (by simp [I.metasEq])
  have hK3 : accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 3) = fDexKey :=
    (wd_slotKey I hMem 3 (by decide)).trans (by simp [I.metasEq])
  have hK4 : accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) = fMktKey :=
    (wd_slotKey I hMem 4 (by decide)).trans (by simp [I.metasEq])
  have hK6 : accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 6) = fMintKey :=
    (wd_slotKey I hMem 6 (by decide)).trans (by simp [I.metasEq])
  have hK9 : accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 9) = fCoreProg :=
    (wd_slotKey I hMem 9 (by decide)).trans (by simp [I.metasEq])
  have hPid : readPubkey s (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + 9) = fModProg := by
    rw [hEqPk, ← show UInt64.ofNat ix.size = 9 by
      rw [hIxSz]
      rfl]
    exact serializeTx_progId_eq c metas sg ix fModProg I.bounds
  have hIx0 : s.mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8) = 2 := by
    have h := ix_readU8_of_memEq (progId := fModProg) I.bounds hMem (off := 0) (by omega)
    change s.mem (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + 0) = _ at h
    rw [UInt64.add_zero] at h
    rw [h, I.ixEq]
    rfl
  have hIxBurn : s.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + 1) = burn := by
    have h := serializeTx_ix_readU64 (progId := fModProg) I.bounds
      (fun x _ => (congrFun hMem x).symm) (off := 1) (by omega)
    change s.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + 1) = _ at h
    rw [h, I.ixEq]
    exact byteArrayReadU64_ix2_wWord I.burnOk
  have hA0 : c.accts (metas[0]'(by omega)).key = some (wAcct fInsPool fModProg (fPoolData 0 1 totSh)) := by
    simp only [I.metasEq]
    exact I.a0
  have hA1 : c.accts (metas[1]'(by omega)).key = some (wAcct recKey fModProg recData) := by
    simp only [I.metasEq]
    exact I.a1
  have hA4 : c.accts (metas[4]'(by omega)).key = some (wAcct fMktKey fCoreProg (fMktData insCash)) := by
    simp only [I.metasEq]
    exact I.a4
  have hA7 : c.accts (metas[7]'(by omega)).key =
      some (wAcct fVaultKey splTokenProgId (fTokData fVaultKey vltSplBal)) := by
    simp only [I.metasEq]
    exact I.a7
  have hPSz : (wAcct fInsPool fModProg (fPoolData 0 1 totSh)).data.size = 168 := hPF.1
  have hRSz : (wAcct recKey fModProg recData).data.size = 136 := I.recSz
  have hMSz : (wAcct fMktKey fCoreProg (fMktData insCash)).data.size = 464 := hMF.1
  have hVSz : (wAcct fVaultKey splTokenProgId (fTokData fVaultKey vltSplBal)).data.size = 165 := hVF.1
  have hL0 : s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0 + ABI.accDataLenOffset) = 168 := by
    rw [wd_slotLen I hMem 0 (by decide), wd_acctOrEmpty hA0]
    exact congrArg UInt64.ofNat hPF.1
  have hL1 : s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1 + ABI.accDataLenOffset) =
      InsRecOff.size := by
    rw [wd_slotLen I hMem 1 (by decide), wd_acctOrEmpty hA1]
    exact congrArg UInt64.ofNat I.recSz
  have hL4 : s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4 + ABI.accDataLenOffset) = 464 := by
    rw [wd_slotLen I hMem 4 (by decide), wd_acctOrEmpty hA4]
    exact congrArg UInt64.ofNat hMF.1
  have hP0Tot := (wd_slotRead64 I hMem 0 (by decide) hA0 InsPoolOff.totalShares
    (hPSz.symm ▸ by decide)).trans hPF.2.2.2.2.2.1
  have hP0Cd := (wd_slotRead64 I hMem 0 (by decide) hA0 InsPoolOff.cooldownSlots
    (hPSz.symm ▸ by decide)).trans hPF.2.2.2.2.1
  have hP0Dl := (wd_slotRead64 I hMem 0 (by decide) hA0 InsPoolOff.withdrawDelaySlots
    (hPSz.symm ▸ by decide)).trans hPF.2.2.2.2.2.2.2.2.2.2.1
  have hP0Bmp := (wd_slotRead8 I hMem 0 (by decide) hA0 InsPoolOff.bump
    (hPSz.symm ▸ by decide)).trans hPF.2.1
  have hR1Sh := wd_slotRead64 I hMem 1 (by decide) hA1 InsRecOff.shares (hRSz.symm ▸ by decide)
  refine ⟨parsed10_of_bounds I.bounds hMLen hIxSz I.nd (valid_of_memEq I.bounds hIxSz hMem),
    ⟨fun a ha => by
      have hNd : ∀ (k : Nat) (hk : k < 10),
          InsuranceModule.requireNonDup (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) s = .ok () s :=
        fun k hk => (requireNonDup_ok_iff ..).mpr
          ⟨(hEq8 _).trans (serializeTx_slot_nonDup c metas sg ix fModProg I.bounds
            (hMLen.symm ▸ hk) (wd_ndAll I k (hMLen.symm ▸ hk))), rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hNd 0 (by decide)
      · exact hNd 1 (by decide)
      · exact hNd 2 (by decide)
      · exact hNd 3 (by decide)
      · exact hNd 4 (by decide)
      · exact hNd 5 (by decide)
      · exact hNd 6 (by decide)
      · exact hNd 7 (by decide)
      · exact hNd 8 (by decide)
      · exact hNd 9 (by decide),
      hWrt 0 (by decide) (by simp [I.metasEq]), hWrt 1 (by decide) (by simp [I.metasEq]),
      bne_iff_ne.mpr (((serializeTx_slot_accIsSigner c metas sg ix fModProg I.bounds (by omega)
        (wd_ndAll I 2 (by omega))).mpr (by simp [I.metasEq, I.sgEq])) ∘ fun h => (hEq8 _).symm.trans h),
      by
        change accOwner s _ = _
        rw [wd_slotOwner I hMem 0 (by decide), wd_acctOrEmpty hA0, hPid]
        rfl,
      hL0.symm ▸ by decide,
      (wd_slotRead32 I hMem 0 (by decide) hA0 InsPoolOff.magic
        (hPSz.symm ▸ by decide)).trans hPF.2.2.2.1,
      (hK9.trans hPF.2.2.2.2.2.2.1.symm).trans (wd_slotReadPk I hMem 0 (by decide) hA0
        InsPoolOff.percolatorProg (hPSz.symm ▸ by decide)).symm,
      (hK3.trans hPF.2.2.2.2.2.2.2.1.symm).trans (wd_slotReadPk I hMem 0 (by decide) hA0
        InsPoolOff.dex (hPSz.symm ▸ by decide)).symm,
      (hK4.trans hPF.2.2.2.2.2.2.2.2.1.symm).trans (wd_slotReadPk I hMem 0 (by decide) hA0
        InsPoolOff.market (hPSz.symm ▸ by decide)).symm,
      (hK6.trans hPF.2.2.2.2.2.2.2.2.2.1.symm).trans (wd_slotReadPk I hMem 0 (by decide) hA0
        InsPoolOff.quoteMint (hPSz.symm ▸ by decide)).symm,
      by
        change accOwner s _ = _
        rw [wd_slotOwner I hMem 1 (by decide), wd_acctOrEmpty hA1, hPid]
        rfl,
      hL1,
      (wd_slotRead32 I hMem 1 (by decide) hA1 InsRecOff.magic
        (hRSz.symm ▸ by decide)).trans I.recMag,
      (wd_slotReadPk I hMem 1 (by decide) hA1 InsRecOff.pool
        (hRSz.symm ▸ by decide)).trans (I.recPool.trans hK0.symm),
      (wd_slotReadPk I hMem 1 (by decide) hA1 InsRecOff.owner
        (hRSz.symm ▸ by decide)).trans (I.recOwner.trans hK2.symm),
      hIxBurn.symm ▸ I.burnPos,
      by
        rw [hR1Sh, hP0Tot]
        exact I.curLeTot,
      by
        rw [hIxBurn, hR1Sh]
        exact I.burnLeCur,
      hP0Tot.symm ▸ I.totPos⟩,
    ⟨hIx0, hIxBurn,
      (wd_slotRead8 I hMem 0 (by decide) hA0 InsPoolOff.poolKind
        (hPSz.symm ▸ by decide)).trans hPF.2.2.1,
      hL0, hP0Cd, hP0Dl, hP0Tot,
      wd_slotRead64 I hMem 1 (by decide) hA1 InsRecOff.pendingWithdrawShares
        (hRSz.symm ▸ by decide),
      wd_slotRead64 I hMem 1 (by decide) hA1 InsRecOff.withdrawUnlockSlot
        (hRSz.symm ▸ by decide),
      wd_slotRead64 I hMem 1 (by decide) hA1 InsRecOff.exitCapPayout
        (hRSz.symm ▸ by decide),
      ((wd_slotRead64 I hMem 4 (by decide) hA4 MktOff.marketId
        (hMSz.symm ▸ by decide)).trans hMF.2.2.1).trans
        (((wd_slotRead64 I hMem 0 (by decide) hA0 InsPoolOff.marketId
          (hPSz.symm ▸ by decide)).trans hPF.2.2.2.2.2.2.2.2.2.2.2).symm),
      (wd_slotRead64 I hMem 4 (by decide) hA4 (poolCashOff 0)
        (hMSz.symm ▸ by decide)).trans hMF.2.2.2.2.1,
      (wd_slotRead32 I hMem 4 (by decide) hA4 MktOff.magic
        (hMSz.symm ▸ by decide)).trans hMF.2.1,
      by
        change accOwner s _ = accKey s _
        rw [wd_slotOwner I hMem 4 (by decide), wd_acctOrEmpty hA4, hK9]
        rfl,
      hL4.symm ▸ by decide, hK9, hK0,
      (wd_slotRead32 I hMem 7 (by decide) hA7 72
        (hVSz.symm ▸ by decide)).trans hVF.2.2.2.2.1⟩,
    ⟨fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact callerAccount_of_bounds I.bounds hPriv (wd_ndAll I) (j := 3) (by omega)
      · exact callerAccount_of_bounds I.bounds hPriv (wd_ndAll I) (j := 4) (by omega)
      · exact callerAccount_of_bounds I.bounds hPriv (wd_ndAll I) (j := 0) (by omega)
      · exact callerAccount_of_bounds I.bounds hPriv (wd_ndAll I) (j := 5) (by omega)
      · exact callerAccount_of_bounds I.bounds hPriv (wd_ndAll I) (j := 6) (by omega)
      · exact callerAccount_of_bounds I.bounds hPriv (wd_ndAll I) (j := 7) (by omega)
      · exact callerAccount_of_bounds I.bounds hPriv (wd_ndAll I) (j := 8) (by omega),
      hWrt 3 (by decide) (by simp [I.metasEq]), hWrt 4 (by decide) (by simp [I.metasEq]),
      hWrt 5 (by decide) (by simp [I.metasEq]), hWrt 7 (by decide) (by simp [I.metasEq]),
      hCW 3 (by decide) (by simp [I.metasEq]), hCW 4 (by decide) (by simp [I.metasEq]),
      hCW 5 (by decide) (by simp [I.metasEq]), hCW 7 (by decide) (by simp [I.metasEq]),
      by
        change pdaDerive (insSeedBytes (poolTag 0) (accKey s _) _ _ _) s.callerProgramId = _
        rw [hK4, hP0Cd, hP0Dl, hP0Bmp, hCid, hK0]
        exact fInsPool_pda,
      hK0.symm ▸ fInsPool_offCurve⟩⟩

#print axioms common_wd_part1

end Percolator.Verify.TypedInsDelayedExitCommonWd1

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitCommonWd1."
