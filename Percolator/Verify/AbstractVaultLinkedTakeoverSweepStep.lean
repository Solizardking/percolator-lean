import Percolator.Verify.AbstractVaultLinkedTakeoverLiqStep
import Percolator.Verify.AbstractVaultLinkedTakeoverSweepWire
import Percolator.Verify.AbstractLinkedClockDeposit
import LeanSVM.Verify.Hygiene

/-!
The fee-sweep CPI of `PercolatorVault` Op 4 as an exact Core step (Issue #176).

`takeover_sweep_step` takes the list-form wire of the Core `DepositCollateral` sweep CPI
(`takeover_sweep_wire`), issued from the state `u2` after the liquidation CPI, and concludes that the commit
of the post-syscall state `s3` relates to a world reached from the post-liquidation world by one step of the
21-op Core relation, with the share projection of the post-liquidation commit, and that `s3` keeps the
serialized skeleton. Its premises about the post-liquidation commit are the ones
`takeover_liq_step` derives: the vault token account at outer slot 7 is an initialized SPL account, and the
protected DEX keeps its owned vault and its key separations.
-/
namespace Percolator.Verify.AbstractVaultLinkedTakeoverSweepStep

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs Percolator
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractCoreTradeOps
open Percolator.Verify.AbstractCore21TierA Percolator.Verify.AbstractCore21ForeignFrame
open Percolator.Verify.AbstractCompShares Percolator.Verify.AbstractCoreShareFrame
open Percolator.Verify.AbstractInsLinkedCpiRefine Percolator.Verify.AbstractOracleLinkedMem
open Percolator.Verify.AbstractLinkedCoreClock Percolator.Verify.AbstractLinkedClockLiquidate
open Percolator.Verify.AbstractLinkedCpiListSpec Percolator.Verify.AbstractLinkedCpiListReplay
open Percolator.Verify.AbstractLinkedCpiListWriteback Percolator.Verify.AbstractLinkedCpiListCommit
open Percolator.Verify.AbstractLinkedCpiListOuter Percolator.Verify.AbstractLinkedCpiListCommitEq
open Percolator.Verify.AbstractLinkedCpiListSkel Percolator.Verify.AbstractLinkedCpiListSkelCpi
open Percolator.Verify.AbstractLinkedCpiListAlloc Percolator.Verify.AbstractLinkedCpiListSlotAccs
open Percolator.Verify.AbstractVaultLinkedTakeoverWire Percolator.Verify.AbstractVaultLinkedTakeoverMid
open Percolator.Verify.AbstractVaultLpTakeoverLiqMode1 Percolator.Verify.AbstractVaultLpTakeoverLiqAux
open Percolator.Verify.AbstractVaultLinkedTakeoverLiq Percolator.Verify.AbstractLinkedClockCore
open Percolator.Verify.AbstractLinkedCpiListPriv Percolator.Verify.AbstractAuthenticLinkedCommitPrims
open Percolator.Verify.AbstractAuthenticLinkedMemEq Percolator.Verify.AbstractCoreLiqBridge
open Percolator.Verify.AbstractVaultLinkedTakeoverSweepWire Percolator.Verify.AbstractLinkedClockDeposit
open Percolator.Verify.AbstractCore21MultiDex Percolator.Verify.AbstractLinkedCpi7Collateral
open Percolator.Verify.AbstractAuthenticLinkedCommitOther Percolator.Verify.AbstractAuthenticLinkedCommitSlot

theorem takeover_sweep_step {coreId vaultId dexKey : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {wMid : AbstractWorld} {s1 u2 uS s3 : SvmState}
    {call : CpiCallArgs} {dp : Ptr} (bounds : AgaveTxBounds c metas sg ix) (hMax : SizesOk c metas)
    (hCore11 : metaKeyOrZero metas 11 = coreId) (hNe22 : coreId ≠ splToken2022ProgId)
    (h13 : 13 ≤ metas.length)
    (hNdAll : ∀ j (hj : j < metas.length), ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).isDup =
      false)
    (sk1 : Skel c metas sg (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)) s1)
    (hA1 : s1.txDataAllocated = 0) (hL1 : s1.linkedCalleeProgs = [pubkeyToBytes coreId])
    (hH1 : s1.cpiHandler = linkedCoreClock coreId c)
    (hP1 : s1.callerSlotPrivileges =
      (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)).callerSlotPrivileges)
    (hR1 : AbsRel coreId (commitTx c metas sg s1) wMid)
    (hTok1 : ∃ vA, (commitTx c metas sg s1).accts (metaKeyOrZero metas 7) = some vA ∧ vA.isInitSplTokenV1)
    (hOwn1 : DexVaultPdaOwned coreId (commitTx c metas sg s1) dexKey)
    (hNoSig1 : ∀ dA, (commitTx c metas sg s1).accts dexKey = some dA → IsDexAcct coreId dA →
      (dexOf dA).vaultPda ∉ [metaKeyOrZero metas 10])
    (hNeD : metaKeyOrZero metas 2 ≠ dexKey)
    (hDisj1 : ∀ dA, (commitTx c metas sg s1).accts dexKey = some dA → IsDexAcct coreId dA →
      metaKeyOrZero metas 2 ≠ (dexOf dA).vaultPda ∧ metaKeyOrZero metas 7 ≠ dexKey ∧
      metaKeyOrZero metas 7 ≠ (dexOf dA).vaultPda)
    (hAbove : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → u2.mem x = s1.mem x)
    (hHi2 : u2.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hA2 : u2.txDataAllocated = s1.txDataAllocated)
    (hH2 : u2.cpiHandler = s1.cpiHandler) (hL2 : u2.linkedCalleeProgs = s1.linkedCalleeProgs)
    (hP2 : u2.callerSlotPrivileges = s1.callerSlotPrivileges)
    (hWire : CpiInvokeSpec u2 uS call (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 11) ⟨dp, 9⟩
      (entriesOf (slotAccs c metas sg sweepIdx)) (viewsOf (slotAccs c metas sg sweepIdx)))
    (hOp : uS.mem dp = IxOp.depositCollateral) (hUA : uS.txDataAllocated = u2.txDataAllocated)
    (hUL : uS.linkedCalleeProgs = u2.linkedCalleeProgs) (hHiS : uS.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSys : sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen uS = .ok 0 s3) :
    ∃ w', AbsRel coreId (commitTx c metas sg s3) w' ∧ AbstractCore21Step dexKey wMid w' ∧
      (∀ track, CoreSep coreId track →
        sharesOf track (commitTx c metas sg s3) = sharesOf track (commitTx c metas sg s1)) ∧
      Skel c metas sg (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)) s3 ∧
      s3.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      ∀ key, (∀ a ∈ slotAccs c metas sg sweepIdx, a.w = true → a.key ≠ key) →
        (commitTx c metas sg s3).accts key = (commitTx c metas sg s1).accts key := by
  have hSL : (txAccSpecs c metas sg).length = metas.length := txAccSpecs_length c metas sg
  have hv := serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix vaultId (linkedCoreClock coreId c)
    bounds
  have sk2 := Skel.above hv sk1 hAbove
  have hCM : commitTx c metas sg u2 = commitTx c metas sg s1 := by
    refine chain_eq_of_accts (funext fun k => ?_) rfl rfl rfl rfl rfl rfl
    refine commitTx_accts_eq_of_slot_readEq c metas sg u2 s1 k fun j hj _ _ hnd => ?_
    obtain ⟨h1, h2, h3, _, h5, h6⟩ := nonDup_slot_bounds hv (hSL ▸ hj) hnd
    rw [h3] at h5
    have hHiJ : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 88 +
        (s1.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by
      rw [sk1.len j hj hnd]
      omega
    exact readChainAcct_eq_of_mem_slot hHiJ fun x hx1 _ => hAbove x (by omega)
  have hG : GoodIdx c metas sg sweepIdx := by
    intro e he
    have hlt : e.1 < metas.length := by
      simp only [sweepIdx, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals dsimp only
      all_goals omega
    exact ⟨hlt, hNdAll e.1 hlt⟩
  have hSlots := outerSlots_slotAccs hG
  have hKeys := keys_nodup hG (by decide : (sweepIdx.map (·.1)).Nodup)
  have hAg := agree_slotAccs bounds sk2 hG
  have hK0 : metaKeyOrZero (metasOf (slotAccs c metas sg sweepIdx)) 0 = metaKeyOrZero metas 2 := rfl
  have hK5 : metaKeyOrZero (metasOf (slotAccs c metas sg sweepIdx)) 5 = metaKeyOrZero metas 7 := rfl
  have hSgE : signersOf (slotAccs c metas sg sweepIdx) = [metaKeyOrZero metas 10] := rfl
  have hWk : ∀ k (hk : k < (slotAccs c metas sg sweepIdx).length), ((slotAccs c metas sg sweepIdx)[k]'hk).w = true →
      (k = 0 ∨ k = 1 ∨ k = 3 ∨ k = 5) ∧
      ((slotAccs c metas sg sweepIdx)[k]'hk).key = metaKeyOrZero (metasOf (slotAccs c metas sg sweepIdx)) k := by
    intro k hk hw
    have hk7 : k < 7 := hk
    match k, hk7 with
    | 0, _ => exact ⟨Or.inl rfl, rfl⟩
    | 1, _ => exact ⟨Or.inr (Or.inl rfl), rfl⟩
    | 2, _ => exact absurd (show false = true from hw) Bool.false_ne_true
    | 3, _ => exact ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    | 4, _ => exact absurd (show false = true from hw) Bool.false_ne_true
    | 5, _ => exact ⟨Or.inr (Or.inr (Or.inr rfl)), rfl⟩
    | 6, _ => exact absurd (show false = true from hw) Bool.false_ne_true
  have h11 : 11 < metas.length := by omega
  obtain ⟨hp1, hp2, _, _, hp5, hp6⟩ := nonDup_slot_bounds hv (hSL ▸ h11) (hNdAll 11 h11)
  have hProgWin : LeanSVM.Verify.WireAuto.CpiBufAuto.inAccMem (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 11) 88 :=
    ⟨by omega, by omega⟩
  have hProgKey : accKey u2 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 11) = coreId :=
    ((sk2.agree bounds h11 (hNdAll 11 h11)).keyEq.trans (metaKeyOrZero_lt h11).symm).trans hCore11
  have hUCpi : uS.cpiHandler = linkedCoreClock coreId c := (hWire.handler.trans hH2).trans hH1
  have hULk : uS.linkedCalleeProgs = [pubkeyToBytes coreId] := (hUL.trans hL2).trans hL1
  have hUAl : uS.txDataAllocated = 0 := (hUA.trans hA2).trans hA1
  generalize hacs : slotAccs c metas sg sweepIdx = acs at hWire hSlots hKeys hAg hK0 hK5 hSgE hWk ⊢
  obtain ⟨hAgB, hRes, hInfosEq, hW, hSpecsEq, _, cs, cs', hM, hStateEq, _, hDisp, hEndMem⟩ :=
    list_replay (prog := coreDispatchClock c) hAg hKeys hProgWin hProgKey hHi2 hWire hUCpi hULk hUAl hSys
  obtain ⟨t, hTop, hMem⟩ := linked_dispatch_replay hStateEq hDisp
  have hSz : (ixOf uS.mem dp (9 : UInt64).toNat).size = 9 := ixOf_size _ _ _
  have hvC := serializeTx_valid_input_of_bounds (commitTx c metas sg u2) (metasOf acs) (signersOf acs)
    (ixOf uS.mem dp (9 : UInt64).toNat) coreId hAgB
  rw [hSz] at hvC
  have hIx0 : (serializeTx (commitTx c metas sg u2) (metasOf acs) (signersOf acs)
      (ixOf uS.mem dp (9 : UInt64).toNat) coreId).mem
      (afterAccsPtr ACC_MEM_LO (txAccSpecs (commitTx c metas sg u2) (metasOf acs) (signersOf acs)) + 8) =
      IxOp.depositCollateral := by
    have hpos : 0 < (ixOf uS.mem dp (9 : UInt64).toNat).size := by
      rw [hSz]
      decide
    have h := serializeTx_ix_byte (commitTx c metas sg u2) (metasOf acs) (signersOf acs)
      (ixOf uS.mem dp (9 : UInt64).toNat) coreId hAgB.2.2 hpos
    rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, ixOf_read uS.mem dp _ 0 (by decide),
      show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at h
    exact h.trans hOp
  have hDep : Core.VaultOps.handleDepositCollateral ACC_MEM_LO
      (serializeTxWithCpi (commitTx c metas sg u2) (metasOf acs) (signersOf acs)
        (ixOf uS.mem dp (9 : UInt64).toNat) coreId defaultCpiHandler) = .ok () t := by
    rw [serializeTxWithCpi_default]
    exact dispatch_depositCollateral hvC hIx0 hTop
  obtain ⟨w', hRT, h21, hShT, hSizes⟩ := deposit_top_facts (dexKey := dexKey) (hCM.symm ▸ hR1) hAgB hNe22 hDep
    (hK5.symm ▸ hCM.symm ▸ hTok1) (hCM.symm ▸ hOwn1) (hSgE.symm ▸ hCM.symm ▸ hNoSig1) (hK0.symm ▸ hNeD)
    (hK0.symm ▸ hK5.symm ▸ hCM.symm ▸ hDisj1)
  have hNdM : (([] : List Pubkey).reverse ++ (metasOf acs).map TxAccMeta.key).Nodup := by
    simpa [metasOf, List.map_map, Function.comp_def] using hKeys
  have hTx := txAccSpecs_of_nodup (commitTx c metas sg u2) (metasOf acs) (signersOf acs) [] (metasOf acs) hNdM
  have hML : (metasOf acs).length = acs.length := by simp [metasOf]
  have hCL : (txAccSpecs (commitTx c metas sg u2) (metasOf acs) (signersOf acs)).length = acs.length :=
    (txAccSpecs_length _ _ _).trans hML
  have hNdC (k : Nat) (hk : k < (txAccSpecs (commitTx c metas sg u2) (metasOf acs) (signersOf acs)).length) :
      ((txAccSpecs (commitTx c metas sg u2) (metasOf acs) (signersOf acs))[k]'hk).isDup = false := by
    rw [List.getElem_of_eq (show txAccSpecs (commitTx c metas sg u2) (metasOf acs) (signersOf acs) = _ from hTx),
      List.getElem_map]
  have hNd : ∀ k (hk : k < (cpiCalleeAccSpecs uS.mem (call.inv uS)).length),
      ((cpiCalleeAccSpecs uS.mem (call.inv uS))[k]'hk).isDup = false := fun k hk => by
    rw [List.getElem_of_eq hSpecsEq]
    exact hNdC k (hSpecsEq ▸ hk)
  have hLenOf (k : Nat) (hk : k < acs.length) :
      (lenAt u2 (acs[k]'hk)).toNat = ((commitTx c metas sg u2).acctOrEmpty (acs[k]'hk).key).data.size := by
    have hA := hAg _ (List.getElem_mem hk)
    unfold lenAt
    rw [hA.dataLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hA.hi
                                                              omega)]
  have hLens : ∀ k (hk : k < acs.length), (acs[k]'hk).w = true →
      t.readU64 (accPtr ACC_MEM_LO (txAccSpecs (commitTx c metas sg u2) (metasOf acs) (signersOf acs)) k +
        ABI.accDataLenOffset) = lenAt u2 (acs[k]'hk) ∧ lenAt u2 (acs[k]'hk) ≤ MAX_ACCOUNT_DATA_LEN := by
    intro k hk hw
    obtain ⟨hki, hKey⟩ := hWk k hk hw
    obtain ⟨a', ha', hSzA⟩ := hSizes k hki
    have hkM : k < (metasOf acs).length := hML ▸ hk
    have hKeyM : ((metasOf acs)[k]'hkM).key = metaKeyOrZero (metasOf acs) k := (metaKeyOrZero_lt hkM).symm
    have hWr : metaIsWritable (metasOf acs) (metaKeyOrZero (metasOf acs) k) = true := by
      rw [← hKey]
      exact (metaIsWritable_metasOf hKeys (List.getElem_mem hk)).trans hw
    have hC := commitTx_writable_at_slot (commitTx c metas sg u2) (metasOf acs) (signersOf acs) t hWr hkM hKeyM
      (hNdC k (hCL ▸ hk))
    rw [ha'] at hC
    have hT : (t.readU64 (accPtr ACC_MEM_LO (txAccSpecs (commitTx c metas sg u2) (metasOf acs) (signersOf acs)) k +
        ABI.accDataLenOffset)).toNat = (lenAt u2 (acs[k]'hk)).toNat := by
      rw [hLenOf k hk, hKey, ← hSzA, Option.some.inj hC, readChainAcctFromSlot_size]
    refine ⟨UInt64.toNat_inj.mp hT, ?_⟩
    obtain ⟨j, hj, hnd, hV, _⟩ := hSlots _ (List.getElem_mem hk)
    have hLj : lenAt u2 (acs[k]'hk) = ((txAccSpecs c metas sg)[j]'(hSL ▸ hj)).dataLen := by
      unfold lenAt
      rw [hV]
      exact sk2.len j hj hnd
    have hM1 := hMax (metas[j]'hj) (List.getElem_mem hj)
    have hB1 := bounds.2.1 (metas[j]'hj) (List.getElem_mem hj)
    rw [hLj, (txAccSpecs_nonDup_fields c metas sg hj hnd).2.2.2.2.2.2]
    exact UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hM1)
  have hAboveU : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → uS.mem x = u2.mem x := fun x hx =>
    hWire.above x (Nat.le_trans hHi2 hx)
  have hEnd : call.infosPtr.toNat + 56 * acs.length ≤ STACK_MEM_HI.toNat := by
    have h := hWire.infosEnd
    simpa [viewsOf] using h
  have hPrivInv : (call.inv uS).callerSlotPrivileges =
      (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)).callerSlotPrivileges :=
    (hWire.privileges.trans hP2).trans hP1
  have hWrO : ∀ a ∈ acs, a.w = true → metaIsWritable metas a.key = true := by
    intro a ha hwa
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨j, hj, hnd, hV, hKj⟩ := hSlots _ (List.getElem_mem hk)
    have hLenI : (call.inv uS).infos.length = acs.length := by
      rw [hInfosEq, infosList_length]
      simp [viewsOf]
    obtain ⟨pI, hE⟩ := infosList_getElem u2 call.infosPtr (viewsOf acs) k (by simpa [viewsOf] using hk)
    have hEl : (call.inv uS).infos[k]'(hLenI ▸ hk) = expectedCpiInfo u2 pI (acs[k]'hk).view := by
      simp only [hInfosEq]
      rw [hE]
      simp [viewsOf]
    have hWk' := hW k hk (hLenI ▸ hk)
    rw [hEl, hV, hwa] at hWk'
    rw [hKj]
    exact metaIsWritable_of_cpiMetaAllowsWrite bounds hj hnd hPrivInv hWk'
  have hEqA := list_commit_eq (coreId := coreId) hv sk2.len hSlots hWrO hKeys hAboveU hRes hInfosEq hEnd hW
    hSpecsEq hAgB hMem.symm hEndMem hLens
  have hRel : AbsRel coreId (commitTx c metas sg s3) w' := absRel_of_accts_eq hRT hEqA rfl
  have geo := geo_of_outer hv sk2.len hSlots hKeys
  have hCB (k : Nat) (hk : k < acs.length) :
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs uS.mem (call.inv uS)) k).toNat + 88 + (lenAt u2 (acs[k]'hk)).toNat <
        2 ^ 64 := by
    have hkC : k < (txAccSpecs (commitTx c metas sg u2) (metasOf acs) (signersOf acs)).length := hCL ▸ hk
    obtain ⟨_, _, h3, _, h5, h6⟩ := nonDup_slot_bounds hvC hkC (hNdC k hkC)
    have hA := hAg _ (List.getElem_mem hk)
    have hDl : ((txAccSpecs (commitTx c metas sg u2) (metasOf acs) (signersOf acs))[k]'hkC).dataLen =
        lenAt u2 (acs[k]'hk) := by
      rw [List.getElem_of_eq (show txAccSpecs (commitTx c metas sg u2) (metasOf acs) (signersOf acs) = _ from hTx),
        List.getElem_map]
      simp only [metasOf, List.getElem_map]
      exact hA.dataLen.symm
    rw [h3, hDl] at h5
    rw [hSpecsEq]
    omega
  have hLensC : ∀ k (hk : k < acs.length), (acs[k]'hk).w = true →
      t.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs uS.mem (call.inv uS)) k + ABI.accDataLenOffset) =
        lenAt u2 (acs[k]'hk) := fun k hk hwk => by
    rw [hSpecsEq]
    exact (hLens k hk hwk).1
  have hLenEnd : ∀ a ∈ acs, a.w = true → s3.readU64 (a.view + ABI.accDataLenOffset) = lenAt u2 a := by
    intro a ha hwa
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    have hSC := list_slot_committed (cs' := cs') (t := t) (cpiEnd := s3) hRes hInfosEq hEnd hW hNd geo hMem.symm
      hEndMem hk hwa (hLensC k hk hwa) (hLens k hk hwa).2 (hCB k hk) Pubkey.zero false
    have hsz := congrArg (fun a => a.data.size) hSC
    simp only [readChainAcctFromSlot_size] at hsz
    exact UInt64.toNat_inj.mp (hsz.trans (congrArg UInt64.toNat (hLensC k hk hwa)))
  have sk3 := Skel.cpi hv sk2 hSlots hWrO hKeys hAboveU hRes hInfosEq hEnd hW hNd hEndMem hLenEnd
  obtain ⟨_, _, _, _, _, hSp3, _⟩ :=
    sysInvokeSignedC_ok0_elim call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen uS s3 hSys
  have hSp3' : s3.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hSp3]
    exact hHiS
  refine ⟨w', hRel, h21, fun track hSep => ?_, sk3, hSp3', fun key hKeyNe => ?_⟩
  · have hE : sharesOf track (commitTx c metas sg s3) =
        sharesOf track (commitTx (commitTx c metas sg u2) (metasOf acs) (signersOf acs) t) := by
      funext k
      unfold sharesOf
      rw [hEqA k]
    rw [hE, hShT track hSep, hCM]
  · have hRO : metaIsWritable (metasOf acs) key = false := by
      apply Bool.eq_false_iff.mpr
      intro hT
      unfold metaIsWritable metasOf at hT
      rw [List.any_map] at hT
      obtain ⟨a, ha, hc⟩ := List.any_eq_true.mp hT
      simp only [Function.comp, Bool.and_eq_true, beq_iff_eq] at hc
      exact hKeyNe a ha hc.2 hc.1
    rw [hEqA key, commitTx_readOnly_eq _ _ _ t hRO, hCM]

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedTakeoverSweepStep."
end Percolator.Verify.AbstractVaultLinkedTakeoverSweepStep
