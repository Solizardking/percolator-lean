import Percolator.Verify.AbstractVaultLinkedTakeoverLiq
import LeanSVM.Verify.Hygiene

/-!
`takeover_liq_step`: the liquidation CPI of `PercolatorVault` Op 4 as an exact Core step (Issue #176).
See `AbstractVaultLinkedTakeoverLiq` for the description.
-/
namespace Percolator.Verify.AbstractVaultLinkedTakeoverLiqStep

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

theorem takeover_liq_step {coreId vaultId dexKey : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {w : AbstractWorld} {n : Nat} {s0 s1 u : SvmState}
    {call : CpiCallArgs} {dp : Ptr} (bounds : AgaveTxBounds c metas sg ix)
    (hPres : WritablePresent c metas) (hMax : SizesOk c metas) (hR : AbsRel coreId c w)
    (hCore11 : metaKeyOrZero metas 11 = coreId) (hVSpl : SingleDexHasVaultSpl coreId c dexKey)
    (hV0 : SingleDexHasVaultSpl coreId c (metaKeyOrZero metas 2))
    (hDisj : ForeignVaultDistinct coreId dexKey c (metaKeyOrZero metas 2))
    (hLen : 13 + n = metas.length)
    (hNdAll : ∀ j (hj : j < metas.length), ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ hj)).isDup =
      false)
    (hAbove0 : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s0.mem x =
      (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)).mem x)
    (hHi0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hP0 : s0.callerSlotPrivileges =
      (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)).callerSlotPrivileges)
    (hWire : CpiInvokeSpec s0 u call (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 11) ⟨dp, 10⟩
      (entriesOf (slotAccs c metas sg (liqIdx n))) (viewsOf (slotAccs c metas sg (liqIdx n))))
    (hOp : u.mem dp = IxOp.liquidate) (hUCpi : u.cpiHandler = linkedCoreClock coreId c)
    (hUA : u.txDataAllocated = 0) (hUL : u.linkedCalleeProgs = [pubkeyToBytes coreId])
    (hSys : sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen u = .ok 0 s1) :
    ∃ wMid, AbsRel coreId (commitTx c metas sg s1) wMid ∧ AbstractCore21Step dexKey w wMid ∧
      (∀ track, CoreSep coreId track → sharesOf track (commitTx c metas sg s1) = sharesOf track c) ∧
      Skel c metas sg (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)) s1 ∧
      s1.txDataAllocated = 0 ∧ s1.linkedCalleeProgs = [pubkeyToBytes coreId] ∧
      s1.cpiHandler = linkedCoreClock coreId c ∧
      s1.callerSlotPrivileges =
        (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)).callerSlotPrivileges ∧
      s1.stackSp = u.stackSp ∧
      (∀ key, (∀ a ∈ slotAccs c metas sg (liqIdx n), a.w = true → a.key ≠ key) →
        (commitTx c metas sg s1).accts key = c.accts key) ∧
      ∃ d, w.dex (metaKeyOrZero metas 2) = some d ∧
        (∀ k, k ≠ metaKeyOrZero metas 2 → wMid.dex k = w.dex k) ∧
        (∃ b, wMid.splBalances d.vaultPda = some b) ∧
        ∀ k vA, c.accts k = some vA → vA.isInitSplTokenV1 → k ≠ d.vaultPda →
          ∃ vA', (commitTx c metas sg s1).accts k = some vA' ∧ vA'.isInitSplTokenV1 ∧
            vA'.splOwner = vA.splOwner ∧ vA'.splDelegateOpt = vA.splDelegateOpt := by
  have hSL : (txAccSpecs c metas sg).length = metas.length := txAccSpecs_length c metas sg
  have hv := serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix vaultId (linkedCoreClock coreId c)
    bounds
  have sk0 := skel_of_above hv hAbove0
  have hCM : commitTx c metas sg s0 = c := commit_unchanged bounds hPres hAbove0
  obtain ⟨hG, hIdxNd⟩ := liqIdx_good hLen hNdAll
  have hSlots := outerSlots_slotAccs hG
  have hKeys := keys_nodup hG hIdxNd
  have hAg := agree_slotAccs bounds sk0 hG
  have hK0 : metaKeyOrZero (metasOf (slotAccs c metas sg (liqIdx n))) 0 = metaKeyOrZero metas 2 := rfl
  have h11 : 11 < metas.length := by omega
  obtain ⟨hp1, hp2, _, _, hp5, hp6⟩ := nonDup_slot_bounds hv (hSL ▸ h11) (hNdAll 11 h11)
  have hProgWin : LeanSVM.Verify.WireAuto.CpiBufAuto.inAccMem (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 11) 88 :=
    ⟨by omega, by omega⟩
  have hProgKey : accKey s0 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 11) = coreId :=
    ((sk0.agree bounds h11 (hNdAll 11 h11)).keyEq.trans (metaKeyOrZero_lt h11).symm).trans hCore11
  generalize hacs : slotAccs c metas sg (liqIdx n) = acs at hWire hSlots hKeys hAg hK0 ⊢
  obtain ⟨hAgB, hRes, hInfosEq, hW, hSpecsEq, _, cs, cs', hM, hStateEq, _, hDisp, hEndMem⟩ :=
    list_replay (prog := coreDispatchClock c) hAg hKeys hProgWin hProgKey hHi0 hWire hUCpi hUL hUA hSys
  have hSz : (ixOf u.mem dp (10 : UInt64).toNat).size = 10 := ixOf_size _ _ _
  have hOpB : byteArrayRead (ixOf u.mem dp (10 : UInt64).toNat) 0 = IxOp.liquidate := by
    rw [ixOf_read u.mem dp _ 0 (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
    exact hOp
  obtain ⟨t, wMid, hMem, hTop, hRT, _, h21⟩ := linked_liquidate_callee_refines (dexKey := dexKey)
    (hCM.symm ▸ hR) (hCM.symm ▸ hVSpl) (hK0.symm ▸ hCM.symm ▸ hV0) (hK0.symm ▸ hCM.symm ▸ hDisj) hAgB hSz hOpB
    hStateEq hDisp
  have hNdM : (([] : List Pubkey).reverse ++ (metasOf acs).map TxAccMeta.key).Nodup := by
    simpa [metasOf, List.map_map, Function.comp_def] using hKeys
  have hTx := txAccSpecs_of_nodup (commitTx c metas sg s0) (metasOf acs) (signersOf acs) [] (metasOf acs) hNdM
  have hML : (metasOf acs).length = acs.length := by simp [metasOf]
  have hCL : (txAccSpecs (commitTx c metas sg s0) (metasOf acs) (signersOf acs)).length = acs.length :=
    (txAccSpecs_length _ _ _).trans hML
  have hNdC (k : Nat) (hk : k < (txAccSpecs (commitTx c metas sg s0) (metasOf acs) (signersOf acs)).length) :
      ((txAccSpecs (commitTx c metas sg s0) (metasOf acs) (signersOf acs))[k]'hk).isDup = false := by
    rw [List.getElem_of_eq (show txAccSpecs (commitTx c metas sg s0) (metasOf acs) (signersOf acs) = _ from hTx),
      List.getElem_map]
  have hNd : ∀ k (hk : k < (cpiCalleeAccSpecs u.mem (call.inv u)).length),
      ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'hk).isDup = false := fun k hk => by
    rw [List.getElem_of_eq hSpecsEq]
    exact hNdC k (hSpecsEq ▸ hk)
  have hvC := serializeTx_valid_input_of_bounds (commitTx c metas sg s0) (metasOf acs) (signersOf acs)
    (ixOf u.mem dp (10 : UInt64).toNat) coreId hAgB
  rw [hSz] at hvC
  have hIx0 : (serializeTx (commitTx c metas sg s0) (metasOf acs) (signersOf acs)
      (ixOf u.mem dp (10 : UInt64).toNat) coreId).mem
      (afterAccsPtr ACC_MEM_LO (txAccSpecs (commitTx c metas sg s0) (metasOf acs) (signersOf acs)) + 8) =
      IxOp.liquidate := by
    have h := serializeTx_ix_byte (commitTx c metas sg s0) (metasOf acs) (signersOf acs)
      (ixOf u.mem dp (10 : UInt64).toNat) coreId hAgB.2.2 (show 0 < _ by rw [hSz]
                                                                         decide)
    rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at h
    exact h.trans hOpB
  have hHdr := core_liquidate_mode1_vm_headers hvC rfl rfl hIx0 (fun h7 => hNdC 7 h7) hTop
  have hLens : ∀ k (hk : k < acs.length), (acs[k]'hk).w = true →
      t.readU64 (accPtr ACC_MEM_LO (txAccSpecs (commitTx c metas sg s0) (metasOf acs) (signersOf acs)) k +
        ABI.accDataLenOffset) = lenAt s0 (acs[k]'hk) ∧ lenAt s0 (acs[k]'hk) ≤ MAX_ACCOUNT_DATA_LEN := by
    intro k hk _
    have hkC : k < (txAccSpecs (commitTx c metas sg s0) (metasOf acs) (signersOf acs)).length := hCL ▸ hk
    obtain ⟨_, _, h3, _, h5, h6⟩ := nonDup_slot_bounds hvC hkC (hNdC k hkC)
    have hA := hAg _ (List.getElem_mem hk)
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hDl : ((txAccSpecs (commitTx c metas sg s0) (metasOf acs) (signersOf acs))[k]'hkC).dataLen =
        lenAt s0 (acs[k]'hk) := by
      rw [List.getElem_of_eq (show txAccSpecs (commitTx c metas sg s0) (metasOf acs) (signersOf acs) = _ from hTx),
        List.getElem_map]
      simp only [metasOf, List.getElem_map]
      exact hA.dataLen.symm
    have hRd : t.readU64 (accPtr ACC_MEM_LO (txAccSpecs (commitTx c metas sg s0) (metasOf acs) (signersOf acs)) k +
        ABI.accDataLenOffset) = lenAt s0 (acs[k]'hk) := by
      rw [← hDl, ← h3]
      exact readU64_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by omega)]
                                         omega) fun x hx => hHdr k hkC (hNdC k hkC) x (Or.inr (Or.inr hx))
    refine ⟨hRd, ?_⟩
    obtain ⟨j, hj, _, _, hKj⟩ := hSlots _ (List.getElem_mem hk)
    have hM1 := hMax (metas[j]'hj) (List.getElem_mem hj)
    rw [← hKj, ← hCM] at hM1
    unfold lenAt
    rw [hA.dataLen]
    exact UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hA.hi
                                                    omega)]
      exact hM1)
  have hAboveU : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → u.mem x = s0.mem x := fun x hx =>
    hWire.above x (Nat.le_trans hHi0 hx)
  have hEnd : call.infosPtr.toNat + 56 * acs.length ≤ STACK_MEM_HI.toNat := by
    have h := hWire.infosEnd
    simpa [viewsOf] using h
  have hPrivInv : (call.inv u).callerSlotPrivileges =
      (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)).callerSlotPrivileges :=
    hWire.privileges.trans hP0
  have hWrO : ∀ a ∈ acs, a.w = true → metaIsWritable metas a.key = true := by
    intro a ha hwa
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨j, hj, hnd, hV, hKj⟩ := hSlots _ (List.getElem_mem hk)
    have hLenI : (call.inv u).infos.length = acs.length := by
      rw [hInfosEq, infosList_length]
      simp [viewsOf]
    obtain ⟨pI, hE⟩ := infosList_getElem s0 call.infosPtr (viewsOf acs) k (by simpa [viewsOf] using hk)
    have hEl : (call.inv u).infos[k]'(hLenI ▸ hk) = expectedCpiInfo s0 pI (acs[k]'hk).view := by
      simp only [hInfosEq]
      rw [hE]
      simp [viewsOf]
    have hWk := hW k hk (hLenI ▸ hk)
    rw [hEl, hV, hwa] at hWk
    rw [hKj]
    exact metaIsWritable_of_cpiMetaAllowsWrite bounds hj hnd hPrivInv hWk
  have hEqA := list_commit_eq (coreId := coreId) hv sk0.len hSlots hWrO hKeys hAboveU hRes hInfosEq hEnd hW
    hSpecsEq hAgB hMem.symm hEndMem hLens
  have hRel : AbsRel coreId (commitTx c metas sg s1) wMid := absRel_of_accts_eq hRT hEqA rfl
  have geo := geo_of_outer hv sk0.len hSlots hKeys
  have hLiq := dispatch_liquidate_top hAgB hSz hOpB hTop
  have hSh : ∀ track, CoreSep coreId track → sharesOf track (commitTx c metas sg s1) = sharesOf track c :=
    fun track hSep => by
      have h := Percolator.Verify.AbstractCoreShareFrameTrade.liquidate_sharesFrame hSep (hCM.symm ▸ hR)
        (lift_single_vault_spl (hCM.symm ▸ hR) (hK0.symm ▸ hCM.symm ▸ hV0)) hAgB
        (defaultCpiHandler_satisfies_cpiPolicyAgave coreId) hLiq
      have hE : sharesOf track (commitTx c metas sg s1) =
          sharesOf track (commitTx (commitTx c metas sg s0) (metasOf acs) (signersOf acs) t) := by
        funext k
        unfold sharesOf
        rw [hEqA k]
      rw [hE, h, hCM]
  have hCB (k : Nat) (hk : k < acs.length) :
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k).toNat + 88 + (lenAt s0 (acs[k]'hk)).toNat <
        2 ^ 64 := by
    have hkC : k < (txAccSpecs (commitTx c metas sg s0) (metasOf acs) (signersOf acs)).length := hCL ▸ hk
    obtain ⟨_, _, h3, _, h5, h6⟩ := nonDup_slot_bounds hvC hkC (hNdC k hkC)
    have hA := hAg _ (List.getElem_mem hk)
    have hDl : ((txAccSpecs (commitTx c metas sg s0) (metasOf acs) (signersOf acs))[k]'hkC).dataLen =
        lenAt s0 (acs[k]'hk) := by
      rw [List.getElem_of_eq (show txAccSpecs (commitTx c metas sg s0) (metasOf acs) (signersOf acs) = _ from hTx),
        List.getElem_map]
      simp only [metasOf, List.getElem_map]
      exact hA.dataLen.symm
    rw [h3, hDl] at h5
    rw [hSpecsEq]
    omega
  have hLensC : ∀ k (hk : k < acs.length), (acs[k]'hk).w = true →
      t.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k + ABI.accDataLenOffset) =
        lenAt s0 (acs[k]'hk) := fun k hk hwk => by
    rw [hSpecsEq]
    exact (hLens k hk hwk).1
  have hLenEnd : ∀ a ∈ acs, a.w = true → s1.readU64 (a.view + ABI.accDataLenOffset) = lenAt s0 a := by
    intro a ha hwa
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    have hSC := list_slot_committed (cs' := cs') (t := t) (cpiEnd := s1) hRes hInfosEq hEnd hW hNd geo hMem.symm
      hEndMem hk hwa (hLensC k hk hwa) (hLens k hk hwa).2 (hCB k hk) Pubkey.zero false
    have hsz := congrArg (fun a => a.data.size) hSC
    simp only [readChainAcctFromSlot_size] at hsz
    exact UInt64.toNat_inj.mp (hsz.trans (congrArg UInt64.toNat (hLensC k hk hwa)))
  have sk1 := Skel.cpi hv sk0 hSlots hWrO hKeys hAboveU hRes hInfosEq hEnd hW hNd hEndMem hLenEnd
  have hProp := list_proposal hProgWin hProgKey hHi0 hWire hUCpi hSys hM hDisp
  have hAl := list_alloc hRes hInfosEq hEnd hW hNd geo hMem.symm hProp hSys fun k hk hwk =>
    ⟨hLensC k hk hwk, by have := hCB k hk
                         omega⟩
  obtain ⟨_, hLk, hPv⟩ := sys_fields hSys
  obtain ⟨_, _, _, _, _, hSp1, hH1, _⟩ :=
    sysInvokeSignedC_ok0_elim call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen u s1 hSys
  have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave coreId
  have hVS := lift_single_vault_spl (hCM.symm ▸ hR : AbsRel coreId (commitTx c metas sg s0) w)
    (hK0.symm ▸ hCM.symm ▸ hV0)
  obtain ⟨kD, kM, kV, kVa, fee, d, d', m, m', pV, pV', pfls', spl', hR2, hD, _, _, _, _, hDV, _, _, _, _, hSplC,
    _, _, _, hKD, hSplAcc, _⟩ := liq_commit_effect (hCM.symm ▸ hR) hVS hAgB hPol hLiq
  have hWM := AbsRel.unique hRT hR2
  rw [hK0] at hKD
  subst hKD
  subst hDV
  obtain ⟨vBal, hvBal⟩ := hVS d (hK0.symm ▸ hD)
  refine ⟨wMid, hRel, h21, hSh, sk1, hAl.trans hUA, hLk.trans hUL, hH1.trans hUCpi,
    hPv.trans (hWire.privileges.trans hP0), hSp1, fun key hKeyNe => ?_, d, hD, fun k hk => ?_, ?_,
    fun k vA hc hi hne => ?_⟩
  · have hRO : metaIsWritable (metasOf acs) key = false := by
      apply Bool.eq_false_iff.mpr
      intro hT
      unfold metaIsWritable metasOf at hT
      rw [List.any_map] at hT
      obtain ⟨a, ha, hc⟩ := List.any_eq_true.mp hT
      simp only [Function.comp, Bool.and_eq_true, beq_iff_eq] at hc
      exact hKeyNe a ha hc.2 hc.1
    rw [hEqA key, commitTx_readOnly_eq _ _ _ t hRO, hCM]
  · rw [hWM]
    simp [mapUpdate, hk]
  · rw [hWM]
    rcases hSplC with ⟨_, hE⟩ | ⟨_, liqTok, vB, lB, hNeT, _, _, _, _, hE⟩
    · exact ⟨vBal, hE ▸ hvBal⟩
    · exact ⟨vB - fee.toNat, by simp [hE, mapUpdate, Ne.symm hNeT]⟩
  · rcases hSplAcc k vA (hCM.symm ▸ hc) hi hne with hU | ⟨vA', h1, h2, _, h4, h5, _⟩
    · obtain ⟨vA', h1, hO, hDt⟩ := hU.1 vA (hCM.symm ▸ hc)
      refine ⟨vA', (hEqA k).trans h1, ?_, ?_, ?_⟩
      · unfold ChainAcct.isInitSplTokenV1 ChainAcct.splState at hi ⊢
        rw [hO, hDt]
        exact hi
      · unfold ChainAcct.splOwner
        rw [hDt]
      · unfold ChainAcct.splDelegateOpt
        rw [hDt]
    · exact ⟨vA', (hEqA k).trans h1, h2, h4, h5⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedTakeoverLiqStep."
end Percolator.Verify.AbstractVaultLinkedTakeoverLiqStep
