import Percolator.Verify.TypedInsDelayedExitCommonSlots
import LeanSVM.Verify.Hygiene

/-!
# Shared Withdraw Hypotheses Part 2: `CorePoolCpiPremises 0` (Issue #148)

Proves `CorePoolCpiPremises 0` algebraically from `FixtureWdInputs` (zero `decide +kernel` on
`serializeMem`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitCommonWd2

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
  LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreCpiDischarge
  Percolator.Verify.TypedInsDelayedExitFixture Percolator.Verify.TypedInsDelayedExitTxGeom
  Percolator.Verify.TypedInsDelayedExitCommonBytes
  Percolator.Verify.TypedInsDelayedExitCommonSlots

theorem common_wd_part2 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {recKey ownerKey destKey : Pubkey} {recData : ByteArray}
    {insCash totSh dexIns dexVlt destBal vltSplBal burn payout : UInt64} {s : SvmState}
    (I : FixtureWdInputs c metas sg ix recKey ownerKey destKey recData
      insCash totSh dexIns dexVlt destBal vltSplBal burn payout)
    (hMem : s.mem = (serializeTx c metas sg ix fModProg).mem)
    (hAlloc : s.txDataAllocated = 0) :
    let specs := txAccSpecs c metas sg
    let v := accPtr ACC_MEM_LO specs
    CorePoolCpiPremises 0 s (v 9) (v 3) (v 4) (v 0) (v 5) (v 6) (v 7) (v 8) payout := by
  have hMLen := wd_metasLen I
  have hDF := fDexData_fields I.dexVltOk I.dexInsOk
  have hMF := fMktData_fields I.insCashOk
  have hMntF := fMintData_fields
  have hDstF := fTokData_fields I.ownerOk I.destBalOk
  have hVltF := fTokData_fields (Or.inl rfl) I.vltSplOk
  have hA3 : c.accts (metas[3]'(by omega)).key =
      some (wAcct fDexKey fCoreProg (fDexData dexVlt dexIns)) := by
    simp only [I.metasEq]
    exact I.a3
  have hA4 : c.accts (metas[4]'(by omega)).key =
      some (wAcct fMktKey fCoreProg (fMktData insCash)) := by
    simp only [I.metasEq]
    exact I.a4
  have hA5 : c.accts (metas[5]'(by omega)).key =
      some (wAcct destKey splTokenProgId (fTokData ownerKey destBal)) := by
    simp only [I.metasEq]
    exact I.a5
  have hA6 : c.accts (metas[6]'(by omega)).key =
      some (wAcct fMintKey splTokenProgId fMintData) := by
    simp only [I.metasEq]
    exact I.a6
  have hA7 : c.accts (metas[7]'(by omega)).key =
      some (wAcct fVaultKey splTokenProgId (fTokData fVaultKey vltSplBal)) := by
    simp only [I.metasEq]
    exact I.a7
  have hK0 : accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0) = fInsPool :=
    (wd_slotKey I hMem 0 (by decide)).trans (by simp [I.metasEq])
  have hK3 : accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 3) = fDexKey :=
    (wd_slotKey I hMem 3 (by decide)).trans (by simp [I.metasEq])
  have hK4 : accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) = fMktKey :=
    (wd_slotKey I hMem 4 (by decide)).trans (by simp [I.metasEq])
  have hK5 : accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5) = destKey :=
    (wd_slotKey I hMem 5 (by decide)).trans (by simp [I.metasEq])
  have hK6 : accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 6) = fMintKey :=
    (wd_slotKey I hMem 6 (by decide)).trans (by simp [I.metasEq])
  have hK7 : accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 7) = fVaultKey :=
    (wd_slotKey I hMem 7 (by decide)).trans (by simp [I.metasEq])
  have hK8 : accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 8) = splTokenProgId :=
    (wd_slotKey I hMem 8 (by decide)).trans (by simp [I.metasEq])
  have hK9 : accKey s (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 9) = fCoreProg :=
    (wd_slotKey I hMem 9 (by decide)).trans (by simp [I.metasEq])
  have hDisjS : ∀ (i j : Nat) (hi : i < 10) (hj : j < 10), i ≠ j →
      let pi := accPtr ACC_MEM_LO (txAccSpecs c metas sg) i
      let pj := accPtr ACC_MEM_LO (txAccSpecs c metas sg) j
      pi.toNat + 88 + (s.readU64 (pi + ABI.accDataLenOffset)).toNat ≤ pj.toNat ∨
        pj.toNat + 88 + (s.readU64 (pj + ABI.accDataLenOffset)).toNat ≤ pi.toNat :=
    fun i j hi hj hne => by
      have hDi := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) i)
        (wd_slotInL I hMem i hi).1.2
      have hDj := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)
        (wd_slotInL I hMem j hj).1.2
      exact (wd_slotDisj I hMem i j hi hj hne).imp (fun h => by omega) (fun h => by omega)
  have hL3 : s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 3 + ABI.accDataLenOffset) =
      DexOff.size := by
    rw [wd_slotLen I hMem 3 (by decide), wd_acctOrEmpty hA3]
    exact congrArg UInt64.ofNat hDF.1
  have hL4 : s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4 + ABI.accDataLenOffset) =
      MktOff.size := by
    rw [wd_slotLen I hMem 4 (by decide), wd_acctOrEmpty hA4]
    exact congrArg UInt64.ofNat hMF.1
  have hL5 : s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5 + ABI.accDataLenOffset) =
      165 := by
    rw [wd_slotLen I hMem 5 (by decide), wd_acctOrEmpty hA5]
    exact congrArg UInt64.ofNat hDstF.1
  have hL6 : s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 6 + ABI.accDataLenOffset) =
      82 := by
    rw [wd_slotLen I hMem 6 (by decide), wd_acctOrEmpty hA6]
    exact congrArg UInt64.ofNat hMntF.1
  have hL7 : s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 7 + ABI.accDataLenOffset) =
      165 := by
    rw [wd_slotLen I hMem 7 (by decide), wd_acctOrEmpty hA7]
    exact congrArg UInt64.ofNat hVltF.1
  exact
    { txAlloc := hAlloc.symm ▸ by decide
      mems := fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (wd_slotInL I hMem 3 (by decide)).1
        · exact (wd_slotInL I hMem 4 (by decide)).1
        · exact (wd_slotInL I hMem 0 (by decide)).1
        · exact (wd_slotInL I hMem 5 (by decide)).1
        · exact (wd_slotInL I hMem 6 (by decide)).1
        · exact (wd_slotInL I hMem 7 (by decide)).1
        · exact (wd_slotInL I hMem 8 (by decide)).1
      nodup := by
        simp only [List.map_cons, List.map_nil, hK3, hK4, hK0, hK5, hK6, hK7, hK8]
        exact I.keysNodup
      lens := fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (wd_slotInL I hMem 3 (by decide)).2
        · exact (wd_slotInL I hMem 4 (by decide)).2
        · exact (wd_slotInL I hMem 0 (by decide)).2
        · exact (wd_slotInL I hMem 5 (by decide)).2
        · exact (wd_slotInL I hMem 6 (by decide)).2
        · exact (wd_slotInL I hMem 7 (by decide)).2
        · exact (wd_slotInL I hMem 8 (by decide)).2
      slotsDisj := by
        simp only [List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq, forall_false, and_true]
        refine ⟨⟨hDisjS 3 4 (by decide) (by decide) (by decide),
            hDisjS 3 0 (by decide) (by decide) (by decide),
            hDisjS 3 5 (by decide) (by decide) (by decide),
            hDisjS 3 6 (by decide) (by decide) (by decide),
            hDisjS 3 7 (by decide) (by decide) (by decide),
            hDisjS 3 8 (by decide) (by decide) (by decide)⟩,
          ⟨hDisjS 4 0 (by decide) (by decide) (by decide),
            hDisjS 4 5 (by decide) (by decide) (by decide),
            hDisjS 4 6 (by decide) (by decide) (by decide),
            hDisjS 4 7 (by decide) (by decide) (by decide),
            hDisjS 4 8 (by decide) (by decide) (by decide)⟩,
          ⟨hDisjS 0 5 (by decide) (by decide) (by decide),
            hDisjS 0 6 (by decide) (by decide) (by decide),
            hDisjS 0 7 (by decide) (by decide) (by decide),
            hDisjS 0 8 (by decide) (by decide) (by decide)⟩,
          ⟨hDisjS 5 6 (by decide) (by decide) (by decide),
            hDisjS 5 7 (by decide) (by decide) (by decide),
            hDisjS 5 8 (by decide) (by decide) (by decide)⟩,
          ⟨hDisjS 6 7 (by decide) (by decide) (by decide),
            hDisjS 6 8 (by decide) (by decide) (by decide)⟩,
          ⟨hDisjS 7 8 (by decide) (by decide) (by decide), fun _ => trivial⟩⟩
      dexOwn := by
        rw [wd_slotOwner I hMem 3 (by decide), wd_acctOrEmpty hA3, hK9]
        rfl
      dexLen := hL3
      dexMagic := (wd_slotRead32 I hMem 3 (by decide) hA3 DexOff.magic (by
        change 0 + 4 ≤ (fDexData dexVlt dexIns).size
        omega)).trans hDF.2.1
      dexMint := hK6.trans (hDF.2.2.2.2.1.symm.trans (wd_slotReadPk I hMem 3 (by decide) hA3
        DexOff.quoteMint (by
          change 8 + 32 ≤ (fDexData dexVlt dexIns).size
          omega)).symm)
      dexVault := hK7.trans (hDF.2.2.2.2.2.1.symm.trans (wd_slotReadPk I hMem 3 (by decide) hA3
        DexOff.vaultPda (by
          change 40 + 32 ≤ (fDexData dexVlt dexIns).size
          omega)).symm)
      mktOwn := by
        rw [wd_slotOwner I hMem 4 (by decide), wd_acctOrEmpty hA4, hK9]
        rfl
      mktLen := hL4
      mktMagic := (wd_slotRead32 I hMem 4 (by decide) hA4 MktOff.magic (by
        change 0 + 4 ≤ (fMktData insCash).size
        omega)).trans hMF.2.1
      mktDex := hK3.trans (hMF.2.2.2.1.symm.trans (wd_slotReadPk I hMem 4 (by decide) hA4
        MktOff.dex (by
          change 16 + 32 ≤ (fMktData insCash).size
          omega)).symm)
      authNZ := by
        rw [(wd_slotReadPk I hMem 4 (by decide) hA4 (poolAuthOff 0) (by
          change 368 + 32 ≤ (fMktData insCash).size
          omega)).trans hMF.2.2.2.2.2]
        decide +kernel
      authEq := hK0.trans (hMF.2.2.2.2.2.symm.trans (wd_slotReadPk I hMem 4 (by decide) hA4
        (poolAuthOff 0) (by
          change 368 + 32 ≤ (fMktData insCash).size
          omega)).symm)
      amtPos := I.payoutPos
      cashGe := by
        rw [(wd_slotRead64 I hMem 4 (by decide) hA4 (poolCashOff 0) (by
          change 184 + 8 ≤ (fMktData insCash).size
          omega)).trans hMF.2.2.2.2.1]
        exact I.payoutLeCash
      totGe := by
        change payout.toNat ≤ (s.readU64 (AccountView.dataPtr
          (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 3) + DexOff.totalInsurance)).toNat
        rw [(wd_slotRead64 I hMem 3 (by decide) hA3 DexOff.totalInsurance (by
          change 104 + 8 ≤ (fDexData dexVlt dexIns).size
          omega)).trans hDF.2.2.2.2.2.2.2]
        exact I.payoutLeDexIns
      vBalGe := by
        rw [(wd_slotRead64 I hMem 3 (by decide) hA3 DexOff.vaultBalance (by
          change 88 + 8 ≤ (fDexData dexVlt dexIns).size
          omega)).trans hDF.2.2.2.2.2.2.1]
        exact I.payoutLeDexVlt
      tokId := hK8
      vaultSz := hL7, mintSz := hL6, destSz := hL5
      vaultOwn := by
        rw [wd_slotOwner I hMem 7 (by decide), wd_acctOrEmpty hA7]
        rfl
      mintOwn := by
        rw [wd_slotOwner I hMem 6 (by decide), wd_acctOrEmpty hA6]
        rfl
      destOwn := by
        rw [wd_slotOwner I hMem 5 (by decide), wd_acctOrEmpty hA5]
        rfl
      mintInit := (wd_slotRead8 I hMem 6 (by decide) hA6 45 (by
        change 45 < fMintData.size
        omega)).trans hMntF.2.2
      mintDec := ((wd_slotRead8 I hMem 6 (by decide) hA6 44 (by
        change 44 < fMintData.size
        omega)).trans hMntF.2.1).trans
        (((wd_slotRead8 I hMem 3 (by decide) hA3 DexOff.decimals (by
          change 6 < (fDexData dexVlt dexIns).size
          omega)).trans hDF.2.2.2.1).symm)
      vaultInit := (wd_slotRead8 I hMem 7 (by decide) hA7 108 (by
        change 108 < (fTokData fVaultKey vltSplBal).size
        omega)).trans hVltF.2.2.2.2.2.1
      destInit := (wd_slotRead8 I hMem 5 (by decide) hA5 108 (by
        change 108 < (fTokData ownerKey destBal).size
        omega)).trans hDstF.2.2.2.2.2.1
      vaultMint := by
        have h := (wd_slotReadPk I hMem 7 (by decide) hA7 0 (by
          change 0 + 32 ≤ (fTokData fVaultKey vltSplBal).size
          omega)).trans hVltF.2.1
        rw [UInt64.add_zero] at h
        exact h.trans hK6.symm
      destMint := by
        have h := (wd_slotReadPk I hMem 5 (by decide) hA5 0 (by
          change 0 + 32 ≤ (fTokData ownerKey destBal).size
          omega)).trans hDstF.2.1
        rw [UInt64.add_zero] at h
        exact h.trans hK6.symm
      vaultNN := (wd_slotRead32 I hMem 7 (by decide) hA7 109 (by
        change 109 + 4 ≤ (fTokData fVaultKey vltSplBal).size
        omega)).trans hVltF.2.2.2.2.2.2
      destNN := (wd_slotRead32 I hMem 5 (by decide) hA5 109 (by
        change 109 + 4 ≤ (fTokData ownerKey destBal).size
        omega)).trans hDstF.2.2.2.2.2.2
      vaultAuth := ((wd_slotReadPk I hMem 7 (by decide) hA7 32 (by
        change 32 + 32 ≤ (fTokData fVaultKey vltSplBal).size
        omega)).trans hVltF.2.2.1).trans hK7.symm
      noDel := Or.inl (by
        rw [(wd_slotRead32 I hMem 7 (by decide) hA7 72 (by
          change 72 + 4 ≤ (fTokData fVaultKey vltSplBal).size
          omega)).trans hVltF.2.2.2.2.1]
        decide)
      debit := by
        unfold splBalance
        rw [(wd_slotRead64 I hMem 7 (by decide) hA7 SPL_TOKEN_AMOUNT_OFF (by
          change 64 + 8 ≤ (fTokData fVaultKey vltSplBal).size
          omega)).trans hVltF.2.2.2.1]
        exact I.payoutLeVault
      credit := by
        unfold splBalance
        rw [(wd_slotRead64 I hMem 5 (by decide) hA5 SPL_TOKEN_AMOUNT_OFF (by
          change 64 + 8 ≤ (fTokData ownerKey destBal).size
          omega)).trans hDstF.2.2.2.1]
        exact I.destNoWrap
      pda := by
        have hVb := (wd_slotRead8 I hMem 3 (by decide) hA3 DexOff.vaultBump (by
          change 5 < (fDexData dexVlt dexIns).size
          omega)).trans hDF.2.2.1
        change pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s _) (s.readU8 _))
          (pubkeyToBytes (accKey s _)) = pubkeyToBytes (accKey s _)
        rw [hK3, hK7, hK9, hVb]
        exact concreteTypedWorld.hVaultDerived
      offCurve := hK7.symm ▸ concreteTypedWorld.hVaultOff }

#print axioms common_wd_part2

end Percolator.Verify.TypedInsDelayedExitCommonWd2

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitCommonWd2."
