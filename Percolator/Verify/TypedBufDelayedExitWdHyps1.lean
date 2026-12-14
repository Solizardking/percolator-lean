import Percolator.Verify.TypedBufDelayedExitWdSlots
import Percolator.Verify.TypedInsDelayedExitCommonSlots
import LeanSVM.Verify.Hygiene

/-!
# Shared Buffer Withdraw Hypotheses Part 1: `Parsed10`, `WdGuards`, & Caller Privs (Issue #167)

Proves `Parsed10`, `WdGuards`, scalar reads, `CallerAccount`, `accCallerWritable`, `poolPda`,
and `poolOffCurve` for `kind = 1` (`fBufPool`) from `BufWdInputs`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedBufDelayedExitWdHyps1

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
  LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedChainComposition
  Percolator.Verify.TypedInsWithdrawExists Percolator.Verify.TypedCoreCpiDischarge
  Percolator.Verify.TypedInsCpiForward Percolator.Verify.TypedInsDelayedExitFixture
  Percolator.Verify.TypedInsDelayedExitTxGeom Percolator.Verify.TypedInsDelayedExitCommonSlots
  Percolator.Verify.TypedBufDelayedExitFixture Percolator.Verify.TypedBufDelayedExitWdSlots

private theorem bwd_ixBytes {ix : ByteArray} {burn : UInt64}
    (hIx : ix = ByteArray.mk #[2] ++ wWord burn) (hBurn : burn = 100 ∨ burn = 400) :
    ix.size = 9 ∧ byteArrayRead ix 0 = 2 ∧ byteArrayReadU64 ix 1 = burn := by
  subst hIx
  rcases hBurn with rfl | rfl
  all_goals decide +kernel

private theorem fBufPool_pda :
    pdaDerive (insSeedBytes (poolTag 1) fMktKey 0 2800 254) (pubkeyToBytes fModProg) =
      pubkeyToBytes fBufPool := by decide +kernel

private theorem fBufPool_offCurve : ConcreteIsOffCurvePda fBufPool := by
  unfold ConcreteIsOffCurvePda
  decide +kernel

theorem bufWd_part1 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {recKey ownerKey destKey : Pubkey}
    {bufCash totSh dexBuf dexVlt destBal vltSplBal burn curSh pend unl xCap pay : UInt64}
    {s : SvmState}
    (I : BufWdInputs c metas sg ix recKey ownerKey destKey
      bufCash totSh dexBuf dexVlt destBal vltSplBal burn curSh pend unl xCap pay)
    (hMem : s.mem = (serializeTx c metas sg ix fModProg).mem)
    (hPriv : s.callerSlotPrivileges = (serializeTx c metas sg ix fModProg).callerSlotPrivileges)
    (hCid : s.callerProgramId = pubkeyToBytes fModProg) :
    let specs := txAccSpecs c metas sg
    let v := accPtr ACC_MEM_LO specs
    let ixS : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩
    let pid : Ptr := afterAccsPtr ACC_MEM_LO specs + 8 + 9
    Parsed10 s ACC_MEM_LO 10 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) pid ixS ∧
    WdGuards s (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) pid ixS ∧
    (s.readU8 (ixS.ptr + 0) = 2 ∧ s.readU64 (ixS.ptr + 1) = burn ∧
      s.readU8 (AccountView.dataPtr (v 0) + InsPoolOff.poolKind) = 1 ∧
      s.readU64 (AccountView.dataPtr (v 0) + InsPoolOff.cooldownSlots) = 0 ∧
      s.readU64 (AccountView.dataPtr (v 0) + InsPoolOff.withdrawDelaySlots) = 2800 ∧
      s.readU64 (AccountView.dataPtr (v 0) + InsPoolOff.totalShares) = totSh ∧
      s.readU64 (AccountView.dataPtr (v 1) + InsRecOff.pendingWithdrawShares) = pend ∧
      s.readU64 (AccountView.dataPtr (v 1) + InsRecOff.withdrawUnlockSlot) = unl ∧
      s.readU64 (AccountView.dataPtr (v 1) + InsRecOff.exitCapPayout) = xCap ∧
      s.readU64 (AccountView.dataPtr (v 4) + MktOff.marketId) =
        s.readU64 (AccountView.dataPtr (v 0) + InsPoolOff.marketId) ∧
      s.readU64 (AccountView.dataPtr (v 4) + poolCashOff 1) = bufCash ∧
      s.readU32 (AccountView.dataPtr (v 4) + MktOff.magic) = MAGIC_MARKET ∧
      readPubkey s (AccountView.ownerPtr (v 4)) = readPubkey s (AccountView.keyPtr (v 9)) ∧
      MktOff.size ≤ s.readU64 (v 4 + ABI.accDataLenOffset) ∧
      accKey s (v 9) = fCoreProg ∧ accKey s (v 0) = fBufPool) ∧
    ((∀ a ∈ [v 3, v 4, v 0, v 5, v 6, v 7, v 8], CallerAccount s a) ∧
      (s.readU8 (v 3 + ABI.accIsWritableOffset) != 0) = true ∧
      (s.readU8 (v 4 + ABI.accIsWritableOffset) != 0) = true ∧
      (s.readU8 (v 5 + ABI.accIsWritableOffset) != 0) = true ∧
      (s.readU8 (v 7 + ABI.accIsWritableOffset) != 0) = true ∧
      SplTokenSpecs.accCallerWritable s (v 3) = true ∧
      SplTokenSpecs.accCallerWritable s (v 4) = true ∧
      SplTokenSpecs.accCallerWritable s (v 5) = true ∧
      SplTokenSpecs.accCallerWritable s (v 7) = true ∧
      pdaDerive (insSeedBytes (poolTag 1) (readPubkey s (AccountView.keyPtr (v 4)))
        (s.readU64 (AccountView.dataPtr (v 0) + InsPoolOff.cooldownSlots))
        (s.readU64 (AccountView.dataPtr (v 0) + InsPoolOff.withdrawDelaySlots))
        (s.readU8 (AccountView.dataPtr (v 0) + InsPoolOff.bump))) s.callerProgramId =
        pubkeyToBytes (accKey s (v 0)) ∧
      ConcreteIsOffCurvePda (accKey s (v 0))) := by
  have hMLen := bwd_metasLen I
  have hIxF := bwd_ixBytes I.ixEq I.burnOk
  have hA0 : c.accts (metas[0]'(by omega)).key = some I.p0 := by simp only [I.metasEq]
                                                                 exact I.a0
  have hA1 : c.accts (metas[1]'(by omega)).key = some I.p1 := by simp only [I.metasEq]
                                                                 exact I.a1
  have hA3 : c.accts (metas[3]'(by omega)).key = some I.p3 := by simp only [I.metasEq]
                                                                 exact I.a3
  have hA4 : c.accts (metas[4]'(by omega)).key = some I.p4 := by simp only [I.metasEq]
                                                                 exact I.a4
  have hK0 : accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) = fBufPool :=
    (bwd_slotKey I hMem 0 (by decide)).trans (by simp [I.metasEq])
  have hK2 : accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 2) = ownerKey :=
    (bwd_slotKey I hMem 2 (by decide)).trans (by simp [I.metasEq])
  have hK3 : accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 3) = fDexKey :=
    (bwd_slotKey I hMem 3 (by decide)).trans (by simp [I.metasEq])
  have hK4 : accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) = fMktKey :=
    (bwd_slotKey I hMem 4 (by decide)).trans (by simp [I.metasEq])
  have hK6 : accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 6) = fMintKey :=
    (bwd_slotKey I hMem 6 (by decide)).trans (by simp [I.metasEq])
  have hK9 : accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 9) = fCoreProg :=
    (bwd_slotKey I hMem 9 (by decide)).trans (by simp [I.metasEq])
  have hPid : readPubkey s (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + 9) = fModProg := by
    have h := serializeTx_progId_eq c metas sg ix fModProg I.bounds
    rw [hIxF.1] at h
    exact (congrArg (fun m => memReadPubkey m _) hMem).trans h
  have hO0 : accOwner s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) = fModProg := by
    rw [bwd_slotOwner I hMem 0 (by decide), bAcctOrEmpty hA0, I.p0Own]
  have hO1 : accOwner s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1) = fModProg := by
    rw [bwd_slotOwner I hMem 1 (by decide), bAcctOrEmpty hA1, I.p1Own]
  have hO4 : accOwner s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) = fCoreProg := by
    rw [bwd_slotOwner I hMem 4 (by decide), bAcctOrEmpty hA4, I.p4Own]
  have hL0 : s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0 + ABI.accDataLenOffset) = 168 := by
    rw [bwd_slotLen I hMem 0 (by decide), bAcctOrEmpty hA0, I.p0Sz]
    rfl
  have hL1 : s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1 + ABI.accDataLenOffset) = 136 := by
    rw [bwd_slotLen I hMem 1 (by decide), bAcctOrEmpty hA1, I.p1Sz]
    rfl
  have hL4 : s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4 + ABI.accDataLenOffset) = 464 := by
    rw [bwd_slotLen I hMem 4 (by decide), bAcctOrEmpty hA4, I.p4Sz]
    rfl
  have hBurnRd : s.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + 1) = burn :=
    (serializeTx_ix_readU64 (progId := fModProg) I.bounds (fun p _ => (congrFun hMem p).symm)
      (off := 1) (by omega)).trans hIxF.2.2
  have hWrt : ∀ (j : Nat) (hj : j < 10), (metas[j]'(by omega)).isWritable = true →
      (s.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accIsWritableOffset) != 0) = true :=
    fun j hj hmw => by
      have h := (serializeTx_slot_accIsWritable c metas sg ix fModProg I.bounds (by omega)
        (bwd_nd I j hj)).mpr (List.any_eq_true.mpr ⟨metas[j]'(by omega), List.getElem_mem _,
          by simp [hmw]⟩)
      unfold SvmState.readU8 at h ⊢
      rw [hMem]
      exact bne_iff_ne.mpr h
  have hSgn2 : (s.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 2 + ABI.accIsSignerOffset) != 0) =
      true := by
    have h := (serializeTx_slot_accIsSigner c metas sg ix fModProg I.bounds (j := 2) (by omega)
      (bwd_nd I 2 (by decide))).mpr (by simp [I.metasEq, I.sgEq])
    unfold SvmState.readU8 at h ⊢
    rw [hMem]
    exact bne_iff_ne.mpr h
  have hNdAll : ∀ (k : Nat) (hk : k < metas.length), ((txAccSpecs c metas sg)[k]'(by
      rw [txAccSpecs_length]
      exact hk)).isDup = false := fun k hk => bwd_nd I k (hMLen ▸ hk)
  have hCall : ∀ (j : Nat) (hj : j < 10),
      CallerAccount s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) := fun j hj =>
    callerAccount_of_bounds I.bounds hPriv hNdAll (j := j) (by omega)
  have hCWrt : ∀ (j : Nat) (hj : j < 10), (metas[j]'(by omega)).isWritable = true →
      SplTokenSpecs.accCallerWritable s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) = true :=
    fun j hj hmw =>
      (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c metas sg ix fModProg I.bounds hPriv
        (j := j) (by omega) (hNdAll j (by omega))).mpr
        (List.any_eq_true.mpr ⟨metas[j]'(by omega), List.getElem_mem _, by simp [hmw]⟩)
  have hvS : ValidSerializedInput s ACC_MEM_LO (txAccSpecs c metas sg) 9 :=
    valid_of_memEq I.bounds hIxF.1 hMem
  have hParse10 := parsed10_of_bounds I.bounds hMLen hIxF.1 (fun k => bwd_nd I k.val k.isLt) hvS
  have hCd0 : s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) +
      InsPoolOff.cooldownSlots) = 0 :=
    (bwd_rd64 I hMem 0 (by decide) hA0 InsPoolOff.cooldownSlots (I.p0Sz.symm ▸ by decide)).trans I.p0Cd
  have hDl2800 : s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) +
      InsPoolOff.withdrawDelaySlots) = 2800 :=
    (bwd_rd64 I hMem 0 (by decide) hA0 InsPoolOff.withdrawDelaySlots (I.p0Sz.symm ▸ by decide)).trans
      I.p0Delay
  have hTotRd : s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) +
      InsPoolOff.totalShares) = totSh :=
    (bwd_rd64 I hMem 0 (by decide) hA0 InsPoolOff.totalShares (I.p0Sz.symm ▸ by decide)).trans I.p0Tot
  have hShRd : s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1) +
      InsRecOff.shares) = curSh :=
    (bwd_rd64 I hMem 1 (by decide) hA1 InsRecOff.shares (I.p1Sz.symm ▸ by decide)).trans I.p1Sh
  have hBump : s.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) +
      InsPoolOff.bump) = 254 :=
    (bwd_rd8 I hMem 0 (by decide) hA0 InsPoolOff.bump (I.p0Sz.symm ▸ by decide)).trans I.p0Bump
  have hNdOk : ∀ (j : Nat) (hj : j < 10),
      InsuranceModule.requireNonDup (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) s = .ok () s :=
    fun j hj => by
      have hNd := serializeTx_slot_nonDup c metas sg ix fModProg I.bounds (by omega) (bwd_nd I j hj)
      unfold InsuranceModule.requireNonDup AccountView.requireNonDup rawLoadU8 SolanaM.require
      have hRd : s.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) = ABI.nonDupMarker :=
        (congrFun hMem _).trans hNd
      simp only [Bind.bind, SolanaM.bind, hRd, beq_self_eq_true, ↓reduceIte]
      rfl
  refine ⟨hParse10,
    { nd := by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals exact hNdOk _ (by decide)
      poolW := hWrt 0 (by decide) (by simp [I.metasEq])
      recW := hWrt 1 (by decide) (by simp [I.metasEq])
      ownerS := hSgn2
      poolOwn := hO0.trans hPid.symm
      poolLen := hL0.symm ▸ by decide
      poolMag := (bwd_rd32 I hMem 0 (by decide) hA0 InsPoolOff.magic (I.p0Sz.symm ▸ by decide)).trans
        I.p0Mag
      percKey := hK9.trans ((bwd_rdPk I hMem 0 (by decide) hA0 InsPoolOff.percolatorProg
        (I.p0Sz.symm ▸ by decide)).trans I.p0Core).symm
      dexKey := hK3.trans ((bwd_rdPk I hMem 0 (by decide) hA0 InsPoolOff.dex
        (I.p0Sz.symm ▸ by decide)).trans I.p0Dex).symm
      mktKey := hK4.trans ((bwd_rdPk I hMem 0 (by decide) hA0 InsPoolOff.market
        (I.p0Sz.symm ▸ by decide)).trans I.p0Mkt).symm
      mintKey := hK6.trans ((bwd_rdPk I hMem 0 (by decide) hA0 InsPoolOff.quoteMint
        (I.p0Sz.symm ▸ by decide)).trans I.p0Mint).symm
      recOwn := hO1.trans hPid.symm
      recLen := hL1
      recMag := (bwd_rd32 I hMem 1 (by decide) hA1 InsRecOff.magic (I.p1Sz.symm ▸ by decide)).trans
        I.p1Mag
      recPool := ((bwd_rdPk I hMem 1 (by decide) hA1 InsRecOff.pool
        (I.p1Sz.symm ▸ by decide)).trans I.p1Pool).trans hK0.symm
      recOwner := ((bwd_rdPk I hMem 1 (by decide) hA1 InsRecOff.owner
        (I.p1Sz.symm ▸ by decide)).trans I.p1Owner).trans hK2.symm
      burnPos := hBurnRd.symm ▸ I.burnPos
      curLeTot := by rw [hShRd, hTotRd]
                     exact I.curLeTot
      burnLeCur := by rw [hBurnRd, hShRd]
                      exact I.burnLeCur
      totPos := hTotRd.symm ▸ I.totPos },
    ⟨(ix_readU8_of_memEq (progId := fModProg) I.bounds hMem (off := 0) (by omega)).trans hIxF.2.1,
     hBurnRd,
     (bwd_rd8 I hMem 0 (by decide) hA0 InsPoolOff.poolKind (I.p0Sz.symm ▸ by decide)).trans I.p0Kind,
     hCd0, hDl2800, hTotRd,
     (bwd_rd64 I hMem 1 (by decide) hA1 InsRecOff.pendingWithdrawShares (I.p1Sz.symm ▸ by decide)).trans
       I.p1Pend,
     (bwd_rd64 I hMem 1 (by decide) hA1 InsRecOff.withdrawUnlockSlot (I.p1Sz.symm ▸ by decide)).trans
       I.p1Unl,
     (bwd_rd64 I hMem 1 (by decide) hA1 InsRecOff.exitCapPayout (I.p1Sz.symm ▸ by decide)).trans
       I.p1Cap,
     by rw [(bwd_rd64 I hMem 4 (by decide) hA4 MktOff.marketId (I.p4Sz.symm ▸ by decide)).trans I.p4MId,
          (bwd_rd64 I hMem 0 (by decide) hA0 InsPoolOff.marketId (I.p0Sz.symm ▸ by decide)).trans I.p0MId],
     (bwd_rd64 I hMem 4 (by decide) hA4 MktOff.buffer (I.p4Sz.symm ▸ by decide)).trans I.p4Buf,
     (bwd_rd32 I hMem 4 (by decide) hA4 MktOff.magic (I.p4Sz.symm ▸ by decide)).trans I.p4Mag,
     hO4.trans hK9.symm, hL4.symm ▸ by decide, hK9, hK0⟩,
    ⟨by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact hCall _ (by decide),
     hWrt 3 (by decide) (by simp [I.metasEq]), hWrt 4 (by decide) (by simp [I.metasEq]),
     hWrt 5 (by decide) (by simp [I.metasEq]), hWrt 7 (by decide) (by simp [I.metasEq]),
     hCWrt 3 (by decide) (by simp [I.metasEq]), hCWrt 4 (by decide) (by simp [I.metasEq]),
     hCWrt 5 (by decide) (by simp [I.metasEq]), hCWrt 7 (by decide) (by simp [I.metasEq]),
     by change pdaDerive (insSeedBytes (poolTag 1) (accKey s _) _ _ _) s.callerProgramId = _
        rw [hK4, hCd0, hDl2800, hBump, hCid, hK0]
        exact fBufPool_pda,
     hK0.symm ▸ fBufPool_offCurve⟩⟩

#print axioms bufWd_part1

end Percolator.Verify.TypedBufDelayedExitWdHyps1

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedBufDelayedExitWdHyps1."
