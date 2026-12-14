import Percolator.Verify.TypedBufDelayedExitWdHyps1
import LeanSVM.Verify.Hygiene

/-!
# Shared Buffer Withdraw Hypotheses Part 2A: `CorePoolCpiPremises 1` (Issue #167)

Proves `CorePoolCpiPremises 1` on `s` directly from `BufWdInputs`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedBufDelayedExitWdCore

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
  LeanSVM.Verify.ChainLiveness
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsWithdrawExists
  Percolator.Verify.TypedCoreCpiDischarge Percolator.Verify.TypedInsDelayedExitFixture
  Percolator.Verify.TypedInsDelayedExitTxGeom Percolator.Verify.TypedBufDelayedExitFixture
  Percolator.Verify.TypedBufDelayedExitWdSlots

private theorem fMint_fields :
    fMintData.size = 82 ∧ byteArrayRead fMintData 44 = 6 ∧ byteArrayRead fMintData 45 = 1 := by
  decide +kernel

private theorem fVault_pda :
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT fDexKey 255) (pubkeyToBytes fCoreProg) =
      pubkeyToBytes fVaultKey := by decide +kernel

private theorem fVault_offCurve : ConcreteIsOffCurvePda fVaultKey := by
  unfold ConcreteIsOffCurvePda
  decide +kernel
private theorem fBufPool_nz : fBufPool ≠ Pubkey.zero := by decide +kernel

theorem bufWd_coreCpi {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {recKey ownerKey destKey : Pubkey}
    {bufCash totSh dexBuf dexVlt destBal vltSplBal burn curSh pend unl xCap pay : UInt64}
    {s : SvmState}
    (I : BufWdInputs c metas sg ix recKey ownerKey destKey
      bufCash totSh dexBuf dexVlt destBal vltSplBal burn curSh pend unl xCap pay)
    (hMem : s.mem = (serializeTx c metas sg ix fModProg).mem)
    (hAlloc : s.txDataAllocated = 0) :
    let specs := txAccSpecs c metas sg
    let v := accPtr ACC_MEM_LO specs
    CorePoolCpiPremises 1 s (v 9) (v 3) (v 4) (v 0) (v 5) (v 6) (v 7) (v 8) pay := by
  have hMLen := bwd_metasLen I
  have hMntF := fMint_fields
  have hA3 : c.accts (metas[3]'(by omega)).key = some I.p3 := by simp only [I.metasEq]
                                                                 exact I.a3
  have hA4 : c.accts (metas[4]'(by omega)).key = some I.p4 := by simp only [I.metasEq]
                                                                 exact I.a4
  have hA5 : c.accts (metas[5]'(by omega)).key = some I.p5 := by simp only [I.metasEq]
                                                                 exact I.a5
  have hA6 : c.accts (metas[6]'(by omega)).key = some I.p6 := by simp only [I.metasEq]
                                                                 exact I.a6
  have hA7 : c.accts (metas[7]'(by omega)).key = some I.p7 := by simp only [I.metasEq]
                                                                 exact I.a7
  have hK0 : accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) = fBufPool :=
    (bwd_slotKey I hMem 0 (by decide)).trans (by simp [I.metasEq])
  have hK3 : accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 3) = fDexKey :=
    (bwd_slotKey I hMem 3 (by decide)).trans (by simp [I.metasEq])
  have hK4 : accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) = fMktKey :=
    (bwd_slotKey I hMem 4 (by decide)).trans (by simp [I.metasEq])
  have hK6 : accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 6) = fMintKey :=
    (bwd_slotKey I hMem 6 (by decide)).trans (by simp [I.metasEq])
  have hK7 : accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 7) = fVaultKey :=
    (bwd_slotKey I hMem 7 (by decide)).trans (by simp [I.metasEq])
  have hK8 : accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 8) = splTokenProgId :=
    (bwd_slotKey I hMem 8 (by decide)).trans (by simp [I.metasEq])
  have hK9 : accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 9) = fCoreProg :=
    (bwd_slotKey I hMem 9 (by decide)).trans (by simp [I.metasEq])
  have hIn (j : Nat) (hj : j < 10) := bwd_inAcc I hMem j hj
  have hPair (i j : Nat) (hi : i < 10) (hj : j < 10) (hne : i ≠ j) :
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i).toNat + 88 +
        (s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i + ABI.accDataLenOffset)).toNat ≤
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat ∨
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 88 +
        (s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accDataLenOffset)).toNat ≤
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i).toNat := by
    have hD := bwd_disj I hMem i j hi hj hne
    have hDi := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) i) (hIn i hi).1.2
    have hDj := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) (hIn j hj).1.2
    have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    exact hD.imp (fun hl => by omega) (fun hr => by omega)
  have hNeK (i j : Nat) (hi : i < 10) (hj : j < 10) (hne : i ≠ j) :
      accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i) ≠
        accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) := by
    rw [bwd_slotKey I hMem i hi, bwd_slotKey I hMem j hj]
    have hPw := List.pairwise_iff_getElem.mp I.keysNodup
    have hML : (metas.map TxAccMeta.key).length = 10 := by rw [List.length_map, hMLen]
    intro hEq
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hPw i j (by omega) (by omega) hlt (by simpa only [List.getElem_map] using hEq)
    · exact hPw j i (by omega) (by omega) hgt (by simpa only [List.getElem_map] using hEq.symm)
  have hAuth4 : readPubkey s (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) +
      poolAuthOff 1) = fBufPool :=
    (bwd_rdPk I hMem 4 (by decide) hA4 MktOff.bufferAuth (I.p4Sz.symm ▸ by decide)).trans I.p4Auth
  have hBuf4 : s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) +
      poolCashOff 1) = bufCash :=
    (bwd_rd64 I hMem 4 (by decide) hA4 MktOff.buffer (I.p4Sz.symm ▸ by decide)).trans I.p4Buf
  have hTot3 : s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 3) +
      DexOff.totalBuffer) = dexBuf :=
    (bwd_rd64 I hMem 3 (by decide) hA3 DexOff.totalBuffer (I.p3Sz.symm ▸ by decide)).trans I.p3Buf
  have hVb3 : s.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 3) +
      DexOff.vaultBalance) = dexVlt :=
    (bwd_rd64 I hMem 3 (by decide) hA3 DexOff.vaultBalance (I.p3Sz.symm ▸ by decide)).trans I.p3VBal
  have hVBal7 : splBalance s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 7) = vltSplBal :=
    (bwd_rd64 I hMem 7 (by decide) hA7 64 (I.p7Sz.symm ▸ by decide)).trans I.p7Bal
  have hDBal5 : splBalance s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5) = destBal :=
    (bwd_rd64 I hMem 5 (by decide) hA5 64 (I.p5Sz.symm ▸ by decide)).trans I.p5Bal
  have hP6Sz : I.p6.data.size = 82 := by rw [I.p6Eq]
                                         exact hMntF.1
  exact
    { txAlloc := hAlloc.symm ▸ by decide
      mems := by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hIn 3 (by decide)).1
        · exact (hIn 4 (by decide)).1
        · exact (hIn 0 (by decide)).1
        · exact (hIn 5 (by decide)).1
        · exact (hIn 6 (by decide)).1
        · exact (hIn 7 (by decide)).1
        · exact (hIn 8 (by decide)).1
      nodup := by
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
          or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hNeK 3 4 (by decide) (by decide) (by decide), hNeK 3 0 (by decide) (by decide) (by decide),
          hNeK 3 5 (by decide) (by decide) (by decide), hNeK 3 6 (by decide) (by decide) (by decide),
          hNeK 3 7 (by decide) (by decide) (by decide), hNeK 3 8 (by decide) (by decide) (by decide)⟩,
          ⟨hNeK 4 0 (by decide) (by decide) (by decide), hNeK 4 5 (by decide) (by decide) (by decide),
           hNeK 4 6 (by decide) (by decide) (by decide), hNeK 4 7 (by decide) (by decide) (by decide),
           hNeK 4 8 (by decide) (by decide) (by decide)⟩,
          ⟨hNeK 0 5 (by decide) (by decide) (by decide), hNeK 0 6 (by decide) (by decide) (by decide),
           hNeK 0 7 (by decide) (by decide) (by decide), hNeK 0 8 (by decide) (by decide) (by decide)⟩,
          ⟨hNeK 5 6 (by decide) (by decide) (by decide), hNeK 5 7 (by decide) (by decide) (by decide),
           hNeK 5 8 (by decide) (by decide) (by decide)⟩,
          ⟨hNeK 6 7 (by decide) (by decide) (by decide), hNeK 6 8 (by decide) (by decide) (by decide)⟩,
          hNeK 7 8 (by decide) (by decide) (by decide)⟩
      lens := by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hIn 3 (by decide)).2
        · exact (hIn 4 (by decide)).2
        · exact (hIn 0 (by decide)).2
        · exact (hIn 5 (by decide)).2
        · exact (hIn 6 (by decide)).2
        · exact (hIn 7 (by decide)).2
        · exact (hIn 8 (by decide)).2
      slotsDisj := by
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, false_implies,
          forall_const, List.Pairwise.nil, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
          · exact hPair 3 4 (by decide) (by decide) (by decide)
          · exact hPair 3 0 (by decide) (by decide) (by decide)
          · exact hPair 3 5 (by decide) (by decide) (by decide)
          · exact hPair 3 6 (by decide) (by decide) (by decide)
          · exact hPair 3 7 (by decide) (by decide) (by decide)
          · exact hPair 3 8 (by decide) (by decide) (by decide)
        · rintro x (rfl | rfl | rfl | rfl | rfl)
          · exact hPair 4 0 (by decide) (by decide) (by decide)
          · exact hPair 4 5 (by decide) (by decide) (by decide)
          · exact hPair 4 6 (by decide) (by decide) (by decide)
          · exact hPair 4 7 (by decide) (by decide) (by decide)
          · exact hPair 4 8 (by decide) (by decide) (by decide)
        · rintro x (rfl | rfl | rfl | rfl)
          · exact hPair 0 5 (by decide) (by decide) (by decide)
          · exact hPair 0 6 (by decide) (by decide) (by decide)
          · exact hPair 0 7 (by decide) (by decide) (by decide)
          · exact hPair 0 8 (by decide) (by decide) (by decide)
        · rintro x (rfl | rfl | rfl)
          · exact hPair 5 6 (by decide) (by decide) (by decide)
          · exact hPair 5 7 (by decide) (by decide) (by decide)
          · exact hPair 5 8 (by decide) (by decide) (by decide)
        · rintro x (rfl | rfl)
          · exact hPair 6 7 (by decide) (by decide) (by decide)
          · exact hPair 6 8 (by decide) (by decide) (by decide)
        · rintro x rfl
          exact hPair 7 8 (by decide) (by decide) (by decide)
      dexOwn := by rw [bwd_slotOwner I hMem 3 (by decide), bAcctOrEmpty hA3, I.p3Own, hK9]
      dexLen := by rw [bwd_slotLen I hMem 3 (by decide), bAcctOrEmpty hA3, I.p3Sz]
                   rfl
      dexMagic := (bwd_rd32 I hMem 3 (by decide) hA3 DexOff.magic (I.p3Sz.symm ▸ by decide)).trans I.p3Mag
      dexMint := hK6.trans ((bwd_rdPk I hMem 3 (by decide) hA3 DexOff.quoteMint
        (I.p3Sz.symm ▸ by decide)).trans I.p3Mint).symm
      dexVault := hK7.trans ((bwd_rdPk I hMem 3 (by decide) hA3 DexOff.vaultPda
        (I.p3Sz.symm ▸ by decide)).trans I.p3Vlt).symm
      mktOwn := by rw [bwd_slotOwner I hMem 4 (by decide), bAcctOrEmpty hA4, I.p4Own, hK9]
      mktLen := by rw [bwd_slotLen I hMem 4 (by decide), bAcctOrEmpty hA4, I.p4Sz]
                   rfl
      mktMagic := (bwd_rd32 I hMem 4 (by decide) hA4 MktOff.magic (I.p4Sz.symm ▸ by decide)).trans I.p4Mag
      mktDex := hK3.trans ((bwd_rdPk I hMem 4 (by decide) hA4 MktOff.dex
        (I.p4Sz.symm ▸ by decide)).trans I.p4Dex).symm
      authNZ := hAuth4.symm ▸ fBufPool_nz
      authEq := hK0.trans hAuth4.symm
      amtPos := I.payPos
      cashGe := hBuf4.symm ▸ I.payLeCash
      totGe := hTot3.symm ▸ I.payLeDexBuf
      vBalGe := hVb3.symm ▸ I.payLeDexVlt
      tokId := hK8
      vaultSz := by rw [bwd_slotLen I hMem 7 (by decide), bAcctOrEmpty hA7, I.p7Sz]
                    rfl
      mintSz := by rw [bwd_slotLen I hMem 6 (by decide), bAcctOrEmpty hA6, hP6Sz]
                   rfl
      destSz := by rw [bwd_slotLen I hMem 5 (by decide), bAcctOrEmpty hA5, I.p5Sz]
                   rfl
      vaultOwn := by rw [bwd_slotOwner I hMem 7 (by decide), bAcctOrEmpty hA7, I.p7Own]
      mintOwn := by rw [bwd_slotOwner I hMem 6 (by decide), bAcctOrEmpty hA6, I.p6Eq]
                    rfl
      destOwn := by rw [bwd_slotOwner I hMem 5 (by decide), bAcctOrEmpty hA5, I.p5Own]
      mintInit := (bwd_rd8 I hMem 6 (by decide) hA6 45 (hP6Sz.symm ▸ by decide)).trans
        (I.p6Eq ▸ hMntF.2.2)
      mintDec := ((bwd_rd8 I hMem 6 (by decide) hA6 44 (hP6Sz.symm ▸ by decide)).trans
        (I.p6Eq ▸ hMntF.2.1)).trans
        ((bwd_rd8 I hMem 3 (by decide) hA3 DexOff.decimals (I.p3Sz.symm ▸ by decide)).trans I.p3Dec).symm
      vaultInit := (bwd_rd8 I hMem 7 (by decide) hA7 108 (I.p7Sz.symm ▸ by decide)).trans I.p7Init
      destInit := (bwd_rd8 I hMem 5 (by decide) hA5 108 (I.p5Sz.symm ▸ by decide)).trans I.p5Init
      vaultMint := by
        have h := ((bwd_rdPk I hMem 7 (by decide) hA7 0 (I.p7Sz.symm ▸ by decide)).trans I.p7Mint).trans
          hK6.symm
        rwa [u64_add_0] at h
      destMint := by
        have h := ((bwd_rdPk I hMem 5 (by decide) hA5 0 (I.p5Sz.symm ▸ by decide)).trans I.p5Mint).trans
          hK6.symm
        rwa [u64_add_0] at h
      vaultNN := (bwd_rd32 I hMem 7 (by decide) hA7 109 (I.p7Sz.symm ▸ by decide)).trans I.p7NN
      destNN := (bwd_rd32 I hMem 5 (by decide) hA5 109 (I.p5Sz.symm ▸ by decide)).trans I.p5NN
      vaultAuth := ((bwd_rdPk I hMem 7 (by decide) hA7 32 (I.p7Sz.symm ▸ by decide)).trans I.p7Auth).trans
        hK7.symm
      noDel := Or.inl (by
        rw [(bwd_rd32 I hMem 7 (by decide) hA7 72 (I.p7Sz.symm ▸ by decide)).trans I.p7Del]
        decide)
      debit := hVBal7.symm ▸ I.payLeVlt
      credit := hDBal5.symm ▸ I.destNoWrap
      pda := by
        have hVb := (bwd_rd8 I hMem 3 (by decide) hA3 DexOff.vaultBump (I.p3Sz.symm ▸ by decide)).trans
          I.p3VBump
        rw [hK3, hVb, hK9, hK7]
        exact fVault_pda
      offCurve := hK7.symm ▸ fVault_offCurve }

#print axioms bufWd_coreCpi

end Percolator.Verify.TypedBufDelayedExitWdCore

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedBufDelayedExitWdCore."
