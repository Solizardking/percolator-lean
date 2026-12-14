import Percolator.Verify.TypedVaultQueueNiDepTransfer
import LeanSVM.Verify.Hygiene

/-! # Concrete `CoreCollateralSuccessInputs` Discharge for Op 2 Linked-Core Deposit Witness -/

namespace Percolator.Verify.TypedVaultQueueNiDepCoreInputs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.TxForward
open Percolator PercolatorVault Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedVaultDepositNoDilution Percolator.Verify.TypedVaultDepositNavPost
open Percolator.Verify.TypedVaultQueueNiFixture Percolator.Verify.TypedVaultQueueNiDepPre
open Percolator.Verify.TypedVaultQueueNiDepApply Percolator.Verify.TypedVaultQueueNiDepCore
open Percolator.Verify.TypedVaultQueueNiDepTab Percolator.Verify.TypedVaultQueueNiDepTransfer

private theorem bind_at {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s t : SvmState} {a : α} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, h]

private theorem req_at (c : Bool) (e : UInt64) (s : SvmState) (hc : c = true) :
    SolanaM.require c e s = .ok () s := by
  simp only [SolanaM.require, hc, ↓reduceIte, SolanaM.pure]

private theorem pkEq_at {s : SvmState} {p q : Ptr} (h : readPubkey s p = readPubkey s q) :
    pubkeyEq p q s = .ok true s :=
  (pubkeyEq_ok_iff p q true s s).mpr ⟨by simp [h], rfl⟩

private theorem reqKeyEq_at {s : SvmState} {p q : Ptr} {e : UInt64} (h : readPubkey s p = readPubkey s q) :
    requireKeyEq p q e s = .ok () s := by
  unfold requireKeyEq
  rw [bind_at (pkEq_at h)]
  exact req_at true e s rfl

private theorem reqKeyNe_at {s : SvmState} {p q : Ptr} {e : UInt64} (h : readPubkey s p ≠ readPubkey s q) :
    requireKeyNe p q e s = .ok () s := by
  unfold requireKeyNe
  rw [bind_at ((pubkeyEq_ok_iff p q false s s).mpr ⟨by simp [h], rfl⟩)]
  exact req_at (!false) e s rfl

private theorem ownedMagic_at {s : SvmState} {acc : AccountView} {pid len : UInt64} {mag : UInt32} {err : UInt64}
    (hOwn : accOwner s acc = readPubkey s pid) (hLen : s.readU64 (acc + ABI.accDataLenOffset) = len)
    (hMag : s.readU32 (acc.dataPtr + 0) = mag) :
    checkOwnedMagic acc pid len mag err s = .ok () s := by
  simp only [checkOwnedMagic, checkOwned, checkMagic, bind_assoc]
  rw [bind_at (reqKeyEq_at hOwn),
      bind_at (show AccountView.dataLen acc s = .ok len s from congrArg (SvmStep.ok · s) hLen),
      bind_at (req_at _ _ s (beq_self_eq_true len)),
      bind_at (show AccountView.readDataU32 acc 0 s = .ok mag s from
        congrArg (SvmStep.ok · s) (by rwa [show acc + (ABI.accDataOffset + 0) = acc.dataPtr + 0 from
          (UInt64.add_assoc acc ABI.accDataOffset 0).symm]))]
  exact req_at _ _ s (beq_self_eq_true mag)

theorem depCoreInputs_ok {table u cs : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    (hFr : MemStackOr vDepS0 table depFoot)
    (hHi : table.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTx : u.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (wire : CpiInvokeSpec table u call (depPtr 9) ix
      (depositEntries (depPtr 4) (depPtr 5) (depPtr 2) (depPtr 3) (depPtr 6) (depPtr 7) (depPtr 8))
      depViews)
    (hIx9 : ix.len = 9) (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hBytes : memReadBytes u.mem (call.inv u).dataPtr 9 = [IxOp.depositCollateral] ++ u64ToLeBytes 1000)
    (hM : marshalCpiCalleeState (accKey table (depPtr 9)) u.mem (call.inv u) = some cs) :
    let specs := cpiCalleeAccSpecs u.mem (call.inv u)
    ∃ I : CoreDepositInputs cs,
      I.dex = accPtr ACC_MEM_LO specs 0 ∧ I.pfl = accPtr ACC_MEM_LO specs 1 ∧
      I.token = accPtr ACC_MEM_LO specs 3 ∧ I.vault = accPtr ACC_MEM_LO specs 5 ∧
      CoreCollateralSuccessInputs I := by
  have hL4 : table.readU64 (depPtr 4 + ABI.accDataLenOffset) = Dex.size :=
    (depTab_dataLen hFr ⟨4, by decide⟩ (by decide)).trans (by decide +kernel)
  have hL5 : table.readU64 (depPtr 5 + ABI.accDataLenOffset) = PflOff.size :=
    (depTab_dataLen hFr ⟨5, by decide⟩ (by decide)).trans (by decide +kernel)
  have hL3 : table.readU64 (depPtr 3 + ABI.accDataLenOffset) = 165 :=
    (depTab_dataLen hFr ⟨3, by decide⟩ (by decide)).trans (by decide +kernel)
  have hL6 : table.readU64 (depPtr 6 + ABI.accDataLenOffset) = 82 :=
    (depTab_dataLen hFr ⟨6, by decide⟩ (by decide)).trans (by decide +kernel)
  have hL7 : table.readU64 (depPtr 7 + ABI.accDataLenOffset) = 165 :=
    (depTab_dataLen hFr ⟨7, by decide⟩ (by decide)).trans (by decide +kernel)
  have hTpId : accKey table (depPtr 8) = splTokenProgId :=
    (depTab_key hFr ⟨8, by decide⟩ (by decide)).trans (by decide +kernel)
  have hK9 : accKey table (depPtr 9) = vPercProg :=
    (depTab_key hFr ⟨9, by decide⟩ (by decide)).trans (by decide +kernel)
  obtain ⟨I, _, hAmtI⟩ := deposit_core_inputs hHi depWins (depNodup hFr) hL4 hL5 hL3 hL6 hL7 hTpId
    wire hIx9 hPriv hBytes hM
  obtain ⟨hTr, hDexAv⟩ := depTransferInputs_ok hFr hHi hTx wire hPriv hM
  have hv := marshalCpiCalleeState_valid_input hM
  have hFields := marshalCpiCalleeState_fields hM
  have hMeta := cpi7_valid_slot_meta wire hHi depWins (depNodup hFr) hPriv hM
  obtain ⟨hSLen, hInf, _, _, _, _⟩ := cpi7_slot_str_disj hHi depWins (depNodup hFr) hM wire
  obtain ⟨_, hUnp, _⟩ := valid7_parse_and_unpack hv hSLen (fun k => (hMeta.1 k).2)
  have hEqU := SvmStep.ok.inj (I.unpack.symm.trans hUnp)
  have hI0 : I.dex = accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0 := congrArg Prod.fst hEqU.1
  have hI1 : I.pfl = accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1 := congrArg (fun x => x.2.1) hEqU.1
  have hI2 : I.owner = accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 2 := congrArg (fun x => x.2.2.1) hEqU.1
  have hI3 : I.token = accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 3 :=
    congrArg (fun x => x.2.2.2.1) hEqU.1
  have hI4 : I.mint = accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 4 :=
    congrArg (fun x => x.2.2.2.2.1) hEqU.1
  have hI5 : I.vault = accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 5 :=
    congrArg (fun x => x.2.2.2.2.2.1) hEqU.1
  have hI6 : I.tokProg = accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 6 :=
    congrArg (fun x => x.2.2.2.2.2.2.1) hEqU.1
  have hIIx : I.ix = ⟨afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) + 8, (call.inv u).dataLen⟩ :=
    congrArg (fun x => x.2.2.2.2.2.2.2.1) hEqU.1
  have hIPid : I.pid = afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) + 8 + (call.inv u).dataLen :=
    congrArg (fun x => x.2.2.2.2.2.2.2.2) hEqU.1
  have hIxLen : I.ix.len = 9 := (congrArg ByteSlice.len hIIx).trans (wire.dataLen.trans hIx9)
  have hPidVal : readPubkey cs I.pid = vPercProg := by
    rw [hIPid, marshalCpiCalleeState_progId hM, hK9]
  have hKey0 : accKey cs I.dex = vDexKey := by
    rw [hI0, hMeta.2.1.1, depTab_key hFr ⟨4, by decide⟩ (by decide)]
    decide +kernel
  have hKey3 : accKey cs I.token = vDepTokKey := by
    rw [hI3, hMeta.2.1.2.2.2.1, depTab_key hFr ⟨3, by decide⟩ (by decide)]
    decide +kernel
  have hKey4 : accKey cs I.mint = vMintKey := by
    rw [hI4, hMeta.2.1.2.2.2.2.1, depTab_key hFr ⟨6, by decide⟩ (by decide)]
    decide +kernel
  have hKey5 : accKey cs I.vault = vDexVaultKey := by
    rw [hI5, hMeta.2.1.2.2.2.2.2.1, depTab_key hFr ⟨7, by decide⟩ (by decide)]
    decide +kernel
  have hKey6 : accKey cs I.tokProg = splTokenProgId := by
    rw [hI6, hMeta.2.1.2.2.2.2.2.2, hTpId]
  have hOwn0 : accOwner cs I.dex = vPercProg := by
    rw [hI0, hMeta.2.2.1.1, depTab_owner hFr ⟨4, by decide⟩ (by decide)]
    decide +kernel
  have hOwn1 : accOwner cs I.pfl = vPercProg := by
    rw [hI1, hMeta.2.2.1.2.1, depTab_owner hFr ⟨5, by decide⟩ (by decide)]
    decide +kernel
  have hOwn4 : accOwner cs I.mint = splTokenProgId := by
    rw [hI4, hMeta.2.2.1.2.2.2.1, depTab_owner hFr ⟨6, by decide⟩ (by decide)]
    decide +kernel
  have hOwn5 : accOwner cs I.vault = splTokenProgId := by
    rw [hI5, hMeta.2.2.1.2.2.2.2, depTab_owner hFr ⟨7, by decide⟩ (by decide)]
    decide +kernel
  have hDexMag : cs.readU32 (I.dex.dataPtr + 0) = MAGIC_DEX := by
    rw [hI0, cpi7_readU32_data wire hHi depMems (depNodup hFr) hM 0 (by decide) rfl hInf.1
      (by rw [hL4]
          decide) (by decide +kernel)]
    exact (depTab_u32 hFr ⟨4, by decide⟩ (by decide) 0 (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).trans (by decide +kernel)
  have hPflMag : cs.readU32 (I.pfl.dataPtr + 0) = MAGIC_PORTFOLIO := by
    rw [hI1, cpi7_readU32_data wire hHi depMems (depNodup hFr) hM 1 (by decide) rfl hInf.2.1
      (by rw [hL5]
          decide) (by decide +kernel)]
    exact (depTab_u32 hFr ⟨5, by decide⟩ (by decide) 0 (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).trans (by decide +kernel)
  have hDexDec : cs.readU8 (I.dex.dataPtr + Dex.decimalsOff) = 6 := by
    change cs.mem (I.dex.dataPtr + Dex.decimalsOff) = 6
    rw [hI0, cpi7_readU8_data wire hHi depMems (depNodup hFr) hM 0 (by decide) rfl hInf.1
      (by rw [hL4]
          decide) (by decide +kernel)]
    exact (depTab_u8 hFr ⟨4, by decide⟩ (by decide) 6 (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)
  have hDexMint : readPubkey cs (Dex.ptr_quoteMint I.dex.dataPtr) = vMintKey := by
    change readPubkey cs (I.dex.dataPtr + 8) = vMintKey
    rw [hI0, cpi7_readPubkey_data wire hHi depMems (depNodup hFr) hM 0 (by decide) rfl hInf.1
      (by rw [hL4]
          decide) (by decide +kernel)]
    exact (depTab_pub hFr ⟨4, by decide⟩ (by decide) 8 (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).trans (by decide +kernel)
  have hDexVpda : readPubkey cs (Dex.ptr_vaultPda I.dex.dataPtr) = vDexVaultKey := by
    change readPubkey cs (I.dex.dataPtr + 40) = vDexVaultKey
    rw [hI0, cpi7_readPubkey_data wire hHi depMems (depNodup hFr) hM 0 (by decide) rfl hInf.1
      (by rw [hL4]
          decide) (by decide +kernel)]
    exact (depTab_pub hFr ⟨4, by decide⟩ (by decide) 40 (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).trans (by decide +kernel)
  have hPflDex : readPubkey cs (PortfolioHeader.ptr_dex I.pfl.dataPtr) = vDexKey := by
    change readPubkey cs (I.pfl.dataPtr + 24) = vDexKey
    rw [hI1, cpi7_readPubkey_data wire hHi depMems (depNodup hFr) hM 1 (by decide) rfl hInf.2.1
      (by rw [hL5]
          decide) (by decide +kernel)]
    exact (depTab_pub hFr ⟨5, by decide⟩ (by decide) 24 (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).trans (by decide +kernel)
  have hDexVb : cs.readU64 (I.dex.dataPtr + Dex.vaultBalanceOff) = 1000 := by
    rw [hI0, cpi7_readU64_data wire hHi depMems (depNodup hFr) hM 0 (by decide) rfl hInf.1
      (by rw [hL4]
          decide) (by decide +kernel)]
    exact (depTab_u64 hFr ⟨4, by decide⟩ (by decide) 88 (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).trans (by decide +kernel)
  have hDexTc : cs.readU64 (I.dex.dataPtr + Dex.totalCapitalOff) = 1000 := by
    rw [hI0, cpi7_readU64_data wire hHi depMems (depNodup hFr) hM 0 (by decide) rfl hInf.1
      (by rw [hL4]
          decide) (by decide +kernel)]
    exact (depTab_u64 hFr ⟨4, by decide⟩ (by decide) 96 (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).trans (by decide +kernel)
  have hPflCap : cs.readU64 (I.pfl.dataPtr + PflOff.capital) = 1000 := by
    rw [hI1, cpi7_readU64_data wire hHi depMems (depNodup hFr) hM 1 (by decide) rfl hInf.2.1
      (by rw [hL5]
          decide) (by decide +kernel)]
    exact (depTab_u64 hFr ⟨5, by decide⟩ (by decide) 88 (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).trans (by decide +kernel)
  refine ⟨I, hI0, hI1, hI3, hI5, ?_⟩
  refine {
    len := by rw [hIxLen]
              decide
    signer := hI2 ▸ hMeta.2.2.2.2.2.2.2.2.1
    wd := hI0 ▸ hMeta.2.2.2.2.1
    wp := hI1 ▸ hMeta.2.2.2.2.2.1
    ownedDex := ownedMagic_at (hOwn0.trans hPidVal.symm) (hI0 ▸ hMeta.2.2.2.1.1.trans hL4) hDexMag
    ownedPfl := ownedMagic_at (hOwn1.trans hPidVal.symm) (hI1 ▸ hMeta.2.2.2.1.2.1.trans hL5) hPflMag
    dexKey := reqKeyEq_at (hKey0.trans hPflDex.symm)
    vaultMint := by
      unfold Core.Kernels.checkDexVaultAndMint Core.Kernels.checkTokenProg
      rw [bind_at ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hI6 ▸ (hMeta.1 ⟨6, by decide⟩).1, rfl⟩),
          bind_at ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hI4 ▸ (hMeta.1 ⟨4, by decide⟩).1, rfl⟩),
          bind_at ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hI5 ▸ (hMeta.1 ⟨5, by decide⟩).1, rfl⟩),
          bind_at ((Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff ..).mpr ⟨rfl, Or.inl hKey6⟩),
          bind_at (reqKeyEq_at (hKey4.trans hDexMint.symm)),
          bind_at (reqKeyEq_at (hKey5.trans hDexVpda.symm)),
          bind_at (reqKeyEq_at (hOwn4.trans hKey6.symm))]
      exact reqKeyEq_at (hOwn5.trans hKey6.symm)
    positive := by rw [hAmtI]
                   decide
    distinct := reqKeyNe_at (by change accKey cs I.token ≠ accKey cs I.vault
                                rw [hKey3, hKey5]
                                decide +kernel)
    transfer := by rw [hAmtI, hDexDec, hI6, hI3, hI4, hI5, hI2]
                   exact hTr
    transferRoom := by unfold MathSpecs.StackRoom
                       rw [hFields.2.2.1]
                       decide
    callerSigner := hI2 ▸ cpi7_callee_signer2 wire hHi depWins (depNodup hFr) hPriv hM
    dexAvoid := by rw [hI0, hI3, hI5]
                   exact hDexAv
    vaultRoom := by rw [hDexVb, hAmtI]
                    decide
    totalRoom := by rw [hDexTc, hAmtI]
                    decide
    capitalRoom := by rw [hPflCap, hAmtI]
                      decide
  }

end Percolator.Verify.TypedVaultQueueNiDepCoreInputs

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiDepCoreInputs."
