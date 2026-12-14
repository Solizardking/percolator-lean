import Percolator.Verify.TypedBufDelayedExitFixture
import Percolator.Verify.TypedInsDelayedExitTxGeom
import LeanSVM.Verify.Hygiene

/-!
# Concrete Op 4 (`RequestWithdraw`, `kind = 1`) Hypotheses on `bChain0` (Issue #167)

Proves `ReqHyps` (`kind = 1`), `reqLive = true`, `peekPoolKind = .ok 1`, and dispatch premises
algebraically via `ChainLiveness.serializeTx_slot_*` (zero `decide +kernel` on `serializeMem`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedBufDelayedExitWitnessReq

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
  LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedChainComposition
  Percolator.Verify.TypedInsWithdrawExists Percolator.Verify.TypedInsRequestCloseExists
  Percolator.Verify.TypedInsDelayedExitFixture Percolator.Verify.TypedInsDelayedExitStepsA
  Percolator.Verify.TypedInsDelayedExitTxGeom Percolator.Verify.TypedBufDelayedExitFixture

private theorem bPoolData_fields :
    let d := fPoolData 1 254 2000
    d.size = 168 ∧ byteArrayRead d InsPoolOff.poolKind.toNat = 1 ∧
    byteArrayReadU32 d InsPoolOff.magic.toNat = MAGIC_INS_POOL ∧
    byteArrayReadU64 d InsPoolOff.totalShares.toNat = 2000 ∧
    byteArrayReadPubkey d InsPoolOff.percolatorProg.toNat = fCoreProg ∧
    byteArrayReadPubkey d InsPoolOff.market.toNat = fMktKey ∧
    byteArrayReadU64 d InsPoolOff.withdrawDelaySlots.toNat = 2800 ∧
    byteArrayReadU64 d InsPoolOff.marketId.toNat = 7 := by decide +kernel

private theorem bRecA0_fields :
    bRecA0Data.size = 136 ∧ byteArrayReadU32 bRecA0Data InsRecOff.magic.toNat = MAGIC_INS_RECPT ∧
    byteArrayReadPubkey bRecA0Data InsRecOff.pool.toNat = fBufPool ∧
    byteArrayReadPubkey bRecA0Data InsRecOff.owner.toNat = fOwnerA ∧
    byteArrayReadU64 bRecA0Data InsRecOff.shares.toNat = 400 ∧
    byteArrayReadU64 bRecA0Data InsRecOff.pendingWithdrawShares.toNat = 0 := by decide +kernel

private theorem bMkt0_fields :
    let d := bMktData 4000
    d.size = 464 ∧ byteArrayReadU32 d MktOff.magic.toNat = MAGIC_MARKET ∧
    byteArrayReadU64 d MktOff.marketId.toNat = 7 ∧
    byteArrayReadU64 d MktOff.buffer.toNat = 4000 := by decide +kernel

private theorem bIxR_fields :
    bIxR.size = 9 ∧ byteArrayRead bIxR 0 = 4 ∧ byteArrayReadU64 bIxR 1 = 400 := by decide +kernel

private theorem bReq_nd (k : Nat) (hk : k < 4) :
    ((txAccSpecs bChain0 bMetasR bSgR)[k]'(by
      rw [txAccSpecs_length]
      exact hk)).isDup = false :=
  bTxAccSpecs_nd (metas := bMetasR) (by decide +kernel) k hk

private theorem bReq_rd64 (j : Nat) (hj : j < 4) {a : ChainAcct}
    (ha : bChain0.accts (bMetasR[j]'hj).key = some a) (off : UInt64) (ho : off.toNat + 8 ≤ a.data.size) :
    (serializeTxWithCpi bChain0 bMetasR bSgR bIxR fModProg defaultCpiHandler).readU64
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) j) + off) =
      byteArrayReadU64 a.data off.toNat :=
  serializeTx_slot_readU64_at bChain0 bMetasR bSgR bIxR fModProg bBoundsR0 hj (bReq_nd j hj) ha off ho

private theorem bReq_rd32 (j : Nat) (hj : j < 4) {a : ChainAcct}
    (ha : bChain0.accts (bMetasR[j]'hj).key = some a) (off : UInt64) (ho : off.toNat + 4 ≤ a.data.size) :
    (serializeTxWithCpi bChain0 bMetasR bSgR bIxR fModProg defaultCpiHandler).readU32
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) j) + off) =
      byteArrayReadU32 a.data off.toNat :=
  serializeTx_slot_readU32_at bChain0 bMetasR bSgR bIxR fModProg bBoundsR0 hj (bReq_nd j hj) ha off ho

private theorem bReq_rdPk (j : Nat) (hj : j < 4) {a : ChainAcct}
    (ha : bChain0.accts (bMetasR[j]'hj).key = some a) (off : UInt64) (ho : off.toNat + 32 ≤ a.data.size) :
    readPubkey (serializeTxWithCpi bChain0 bMetasR bSgR bIxR fModProg defaultCpiHandler)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) j) + off) =
      byteArrayReadPubkey a.data off.toNat :=
  serializeTx_slot_readPubkey_at bChain0 bMetasR bSgR bIxR fModProg bBoundsR0 hj (bReq_nd j hj) ha off ho

private theorem bReq_slot_meta (j : Nat) (hj : j < 4) {a : ChainAcct}
    (ha : bChain0.accts (bMetasR[j]'hj).key = some a) :
    let sR := serializeTxWithCpi bChain0 bMetasR bSgR bIxR fModProg defaultCpiHandler
    accOwner sR (accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) j) = a.owner ∧
    sR.readU64 (accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) j + ABI.accDataLenOffset) =
      UInt64.ofNat a.data.size := by
  have hO := serializeTx_slot_accOwner bChain0 bMetasR bSgR bIxR fModProg bBoundsR0 hj (bReq_nd j hj)
  have hL := serializeTx_slot_accDataLen bChain0 bMetasR bSgR bIxR fModProg bBoundsR0 hj (bReq_nd j hj)
  rw [bAcctOrEmpty ha] at hO hL
  exact ⟨hO, hL⟩

private theorem bReq_key (j : Nat) (hj : j < 4) :
    accKey (serializeTxWithCpi bChain0 bMetasR bSgR bIxR fModProg defaultCpiHandler)
      (accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) j) = (bMetasR[j]'hj).key :=
  serializeTx_slot_accKey bChain0 bMetasR bSgR bIxR fModProg bBoundsR0 hj (bReq_nd j hj)

theorem bChain0_reqPrep :
    let sR := serializeTxWithCpi bChain0 bMetasR bSgR bIxR fModProg defaultCpiHandler
    let specs := txAccSpecs bChain0 bMetasR bSgR
    let v := accPtr ACC_MEM_LO specs
    let ixS : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩
    let pid : Ptr := afterAccsPtr ACC_MEM_LO specs + 8 + 9
    ReqHyps sR 1 ACC_MEM_LO (v 0) (v 1) (v 2) (v 3) ixS pid ∧
    reqLive sR (v 0) (v 3) = true ∧
    peekPoolKind ACC_MEM_LO sR = .ok 1 sR ∧
    Input.parseIxOnly ACC_MEM_LO sR = .ok (4, v 0, ixS, pid) sR ∧
    decide (ixS.len ≥ 1) = true ∧
    sR.readU8 (ixS.ptr + 0) = 4 ∧
    sR.readU64 (ixS.ptr + 1) = 400 ∧
    sR.readU64 (AccountView.dataPtr (v 0) + InsPoolOff.withdrawDelaySlots) = 2800 := by
  let sR := serializeTxWithCpi bChain0 bMetasR bSgR bIxR fModProg defaultCpiHandler
  have hV := serializeTxWithCpi_valid_input_of_bounds bChain0 bMetasR bSgR bIxR fModProg
    defaultCpiHandler bBoundsR0
  have hCh := DispatchAuto.AccountCursorChain.of_valid hV
  have hA0 : bChain0.accts fBufPool = some (wAcct fBufPool fModProg (fPoolData 1 254 2000)) :=
    acctEqB_eq (by decide +kernel)
  have hA1 : bChain0.accts fRecA = some (wAcct fRecA fModProg bRecA0Data) := acctEqB_eq (by decide +kernel)
  have hA3 : bChain0.accts fMktKey = some (wAcct fMktKey fCoreProg (bMktData 4000)) :=
    acctEqB_eq (by decide +kernel)
  have hPF := bPoolData_fields
  have hRF := bRecA0_fields
  have hMF := bMkt0_fields
  have hIxF := bIxR_fields
  have hPid : readPubkey sR (afterAccsPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) + 8 + 9) =
      fModProg := serializeTx_progId_eq bChain0 bMetasR bSgR bIxR fModProg bBoundsR0
  have hK0 : accKey sR (accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) 0) = fBufPool := bReq_key 0 (by decide)
  have hK2 : accKey sR (accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) 2) = fOwnerA := bReq_key 2 (by decide)
  have hK3 : accKey sR (accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) 3) = fMktKey := bReq_key 3 (by decide)
  have hM0 := bReq_slot_meta 0 (by decide) hA0
  have hM1 := bReq_slot_meta 1 (by decide) hA1
  have hM3 := bReq_slot_meta 3 (by decide) hA3
  have hL0 : sR.readU64 (accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) 0 +
      ABI.accDataLenOffset) = 168 := hM0.2.trans (congrArg UInt64.ofNat hPF.1)
  have hL1 : sR.readU64 (accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) 1 +
      ABI.accDataLenOffset) = 136 := hM1.2.trans (congrArg UInt64.ofNat hRF.1)
  have hL3 : sR.readU64 (accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) 3 +
      ABI.accDataLenOffset) = 464 := hM3.2.trans (congrArg UInt64.ofNat hMF.1)
  have hPSz : (wAcct fBufPool fModProg (fPoolData 1 254 2000)).data.size = 168 := hPF.1
  have hRSz : (wAcct fRecA fModProg bRecA0Data).data.size = 136 := hRF.1
  have hMSz : (wAcct fMktKey fCoreProg (bMktData 4000)).data.size = 464 := hMF.1
  have hReq400 : sR.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) + 8 + 1) =
      400 := (serializeTx_ix_readU64 (progId := fModProg) bBoundsR0 (fun _ _ => rfl) (off := 1)
        (by omega)).trans hIxF.2.2
  have hTot2000 : sR.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR
      bSgR) 0) + InsPoolOff.totalShares) = 2000 :=
    (bReq_rd64 0 (by decide) hA0 InsPoolOff.totalShares (hPSz.symm ▸ by decide)).trans hPF.2.2.2.1
  have hDl2800 : sR.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR
      bSgR) 0) + InsPoolOff.withdrawDelaySlots) = 2800 :=
    (bReq_rd64 0 (by decide) hA0 InsPoolOff.withdrawDelaySlots (hPSz.symm ▸ by decide)).trans hPF.2.2.2.2.2.2.1
  have hBuf4000 : sR.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR
      bSgR) 3) + MktOff.buffer) = 4000 :=
    (bReq_rd64 3 (by decide) hA3 MktOff.buffer (hMSz.symm ▸ by decide)).trans hMF.2.2.2
  have hLive : reqLive sR (accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) 0)
      (accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) 3) = true := by
    have hPProg := (bReq_rdPk 0 (by decide) hA0 InsPoolOff.percolatorProg (hPSz.symm ▸ by decide)).trans
      hPF.2.2.2.2.1
    have hMMag := (bReq_rd32 3 (by decide) hA3 MktOff.magic (hMSz.symm ▸ by decide)).trans hMF.2.1
    have hMId := (bReq_rd64 3 (by decide) hA3 MktOff.marketId (hMSz.symm ▸ by decide)).trans hMF.2.2.1
    have hPId := (bReq_rd64 0 (by decide) hA0 InsPoolOff.marketId (hPSz.symm ▸ by decide)).trans hPF.2.2.2.2.2.2.2
    unfold reqLive
    have hO3 : readPubkey sR (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) 3)) =
        fCoreProg := hM3.1
    dsimp only [sR] at hO3 hL3 ⊢
    rw [hO3, hPProg, hL3, hMMag, hMId, hPId]
    decide
  have hIn0 := slot_inAccMem_and_len (progId := fModProg) bBoundsR0 (j := 0) (by decide) (bReq_nd 0 (by decide))
    (by change (bChain0.acctOrEmpty fBufPool).data.size ≤ 10485760
        rw [bAcctOrEmpty hA0]
        omega)
  have hIn1 := slot_inAccMem_and_len (progId := fModProg) bBoundsR0 (j := 1) (by decide) (bReq_nd 1 (by decide))
    (by change (bChain0.acctOrEmpty fRecA).data.size ≤ 10485760
        rw [bAcctOrEmpty hA1]
        omega)
  have hD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) 0) hIn0.1.2
  have hD1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) 1) hIn1.1.2
  have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have h168 : (168 : UInt64).toNat = 168 := rfl
  have h136 : (136 : UInt64).toNat = 136 := rfl
  have hTotPtr : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) 0) +
      InsPoolOff.totalShares).toNat = (accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) 0).toNat + 104 := by
    have hL := hIn0.2.1
    change (AccountView.dataPtr _).toNat + (sR.readU64 _).toNat + _ < 2 ^ 64 at hL
    rw [hL0] at hL
    have h16 : InsPoolOff.totalShares.toNat = 16 := rfl
    rw [u64_add_toNat_noWrap (by omega), hD0, h16]
  have hKind1 : sR.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) 0) +
      InsPoolOff.poolKind) = 1 :=
    (serializeTx_slot_readU8_at bChain0 bMetasR bSgR bIxR fModProg bBoundsR0 (j := 0) (by decide)
      (bReq_nd 0 (by decide)) hA0 InsPoolOff.poolKind (hPSz.symm ▸ by decide)).trans hPF.2.1
  have hParse4 : Input.parseStrict4 ACC_MEM_LO PErr.aliasedAccounts sR =
      .ok (accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) 0,
        accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) 1,
        accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) 2,
        accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) 3,
        ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) + 8, 9⟩,
        afterAccsPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) + 8 + 9) sR := by
    have hP4 := hV.parse4_valid (by rw [txAccSpecs_length]
                                    decide)
    have hN : ∀ (k : Nat) (hk : k < 4), AccountView.requireNonDup
        (accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) k) PErr.aliasedAccounts sR = .ok () sR :=
      fun k hk => by
        have hNd := serializeTx_slot_nonDup bChain0 bMetasR bSgR bIxR fModProg bBoundsR0 hk (bReq_nd k hk)
        have hRd : sR.readU8 (accPtr ACC_MEM_LO (txAccSpecs bChain0 bMetasR bSgR) k) = ABI.nonDupMarker :=
          (congrFun (serializeTxWithCpi_mem bChain0 bMetasR bSgR bIxR fModProg defaultCpiHandler) _).trans hNd
        unfold AccountView.requireNonDup rawLoadU8 SolanaM.require
        simp only [Bind.bind, SolanaM.bind, hRd, beq_self_eq_true, ↓reduceIte]
        rfl
    dsimp only [sR] at hN ⊢
    simp only [Input.parseStrict4, Bind.bind, SolanaM.bind, hP4, hN 0 (by decide), hN 1 (by decide),
      hN 2 (by decide), hN 3 (by decide)]
    rfl
  refine ⟨
    { parsed := hParse4
      ixLen := by decide
      wRec := bne_iff_ne.mpr ((serializeTx_slot_accIsWritable bChain0 bMetasR bSgR bIxR fModProg
        bBoundsR0 (j := 1) (by decide) (bReq_nd 1 (by decide))).mpr (by decide +kernel))
      signer := bne_iff_ne.mpr ((serializeTx_slot_accIsSigner bChain0 bMetasR bSgR bIxR fModProg
        bBoundsR0 (j := 2) (by decide) (bReq_nd 2 (by decide))).mpr (by simp [bMetasR, bSgR]))
      ownPool := by rw [show readPubkey sR (AccountView.ownerPtr (accPtr ACC_MEM_LO
                      (txAccSpecs bChain0 bMetasR bSgR) 0)) = fModProg from hM0.1, hPid]
                    decide
      lenPool := hL0.symm ▸ by decide
      magPool := (congrArg (· == MAGIC_INS_POOL) ((bReq_rd32 0 (by decide) hA0 InsPoolOff.magic
        (hPSz.symm ▸ by decide)).trans hPF.2.2.1)).trans rfl
      ownRec := by rw [show readPubkey sR (AccountView.ownerPtr (accPtr ACC_MEM_LO
                     (txAccSpecs bChain0 bMetasR bSgR) 1)) = fModProg from hM1.1, hPid]
                   decide
      lenRec := hL1.symm ▸ rfl
      magRec := (congrArg (· == MAGIC_INS_RECPT) ((bReq_rd32 1 (by decide) hA1 InsRecOff.magic
        (hRSz.symm ▸ by decide)).trans hRF.2.1)).trans rfl
      poolKey := by rw [(bReq_rdPk 1 (by decide) hA1 InsRecOff.pool (hRSz.symm ▸ by decide)).trans hRF.2.2.1,
                      show readPubkey sR (AccountView.keyPtr (accPtr ACC_MEM_LO
                        (txAccSpecs bChain0 bMetasR bSgR) 0)) = fBufPool from hK0]
                    decide
      ownKey := by rw [(bReq_rdPk 1 (by decide) hA1 InsRecOff.owner (hRSz.symm ▸ by decide)).trans hRF.2.2.2.1,
                     show readPubkey sR (AccountView.keyPtr (accPtr ACC_MEM_LO
                       (txAccSpecs bChain0 bMetasR bSgR) 2)) = fOwnerA from hK2]
                   decide
      reqPos := hReq400.symm ▸ by decide
      delayPos := hDl2800.symm ▸ by decide
      mktKey := by rw [show readPubkey sR (AccountView.keyPtr (accPtr ACC_MEM_LO
                     (txAccSpecs bChain0 bMetasR bSgR) 3)) = fMktKey from hK3,
                     (bReq_rdPk 0 (by decide) hA0 InsPoolOff.market (hPSz.symm ▸ by decide)).trans
                       hPF.2.2.2.2.2.1]
                   decide
      totPos := hTot2000.symm ▸ by decide
      reqLe := by rw [hReq400, (bReq_rd64 1 (by decide) hA1 InsRecOff.shares (hRSz.symm ▸ by decide)).trans
                    hRF.2.2.2.2.1]
                  decide
      pend0 := (congrArg (· == 0) ((bReq_rd64 1 (by decide) hA1 InsRecOff.pendingWithdrawShares
        (hRSz.symm ▸ by decide)).trans hRF.2.2.2.2.2)).trans rfl
      fitNav := fun _ h => by cases h
      fitCap := by rw [reqNav_buffer hLive, hReq400, hBuf4000, hTot2000]
                   decide
      fitUnlock := by rw [hDl2800]
                      decide
      room := ⟨by decide, by decide⟩
      align := by decide
      layRec := by
        have hL := hIn1.2.1
        change (AccountView.dataPtr _).toNat + (sR.readU64 _).toNat + _ < 2 ^ 64 at hL
        rw [hL1] at hL
        exact ⟨by have := hIn1.1.1
                  omega, by omega⟩
      layTot := by
        have hL := hIn0.2.1
        change (AccountView.dataPtr _).toNat + (sR.readU64 _).toNat + _ < 2 ^ 64 at hL
        rw [hL0] at hL
        exact ⟨by have := hIn0.1.1
                  omega, by omega⟩
      disjTot := by
        have hDisj := slot_disj_10240 (progId := fModProg) bBoundsR0 (i := 0) (j := 1) (by decide)
          (by decide) (by decide) (bReq_nd 0 (by decide)) (bReq_nd 1 (by decide))
        change (AccountView.dataPtr _).toNat + (sR.readU64 _).toNat + _ ≤ _ ∨
          (AccountView.dataPtr _).toNat + (sR.readU64 _).toNat + _ ≤ _ at hDisj
        rw [hL0, hL1] at hDisj
        exact hDisj.imp (fun hl => by omega) (fun hr => by omega) },
    hLive,
    by unfold peekPoolKind
       dsimp only [sR] at hL0 hKind1 ⊢
       rw [bind_run hCh.parse]
       have hN4 : UInt64.ofNat (txAccSpecs bChain0 bMetasR bSgR).length = 4 := by
         rw [txAccSpecs_length]
         rfl
       simp only [AccountView.dataLen, rawLoadU64, Bind.bind, SolanaM.bind, hL0, hN4]
       rw [show (decide ((4 : UInt64) ≥ 1) && decide ((168 : UInt64) > InsPoolOff.poolKind)) = true by decide]
       simp only [↓reduceIte, loadU8, rawLoadU8, hKind1],
    hCh.parse, by decide,
    (ix_readU8_of_memEq (c := bChain0) (metas := bMetasR) (sg := bSgR) (ix := bIxR)
      (progId := fModProg) (s := sR) bBoundsR0 rfl (off := 0) (by omega)).trans hIxF.2.1,
    hReq400, hDl2800⟩

#print axioms bChain0_reqPrep

end Percolator.Verify.TypedBufDelayedExitWitnessReq

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedBufDelayedExitWitnessReq."
