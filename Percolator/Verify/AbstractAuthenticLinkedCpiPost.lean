import Percolator.Verify.AbstractAuthenticLinkedCpiCommon
import Percolator.Verify.TypedAuthenticVaultNn

/-!
Unified `.committed`-mode 7-account Core pool CPI postcondition theorem (`core_pool_cpi7_commit`):
bridges `committed_cpi7_replay` + `committed_cpi7_commit_eq` + `cMid_preserves_inv` +
`TypedVaultWire.vaultOpsPres` + `cpi7_common_facts` to derive `w.Inv c'`, `w.Frozen c c'`,
exact post-`Market`, no-wrap / balance bounds, and untouched-key equality on `commitTx c metas sg cpiEnd`.
-/
namespace Percolator.Verify.AbstractAuthenticLinkedCpiPost

open LeanSVM LeanSVM.Verify LeanSVM.Verify.AgaveAuto LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractVaultSpecs Percolator.Verify.TypedVaultWire
open Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractAuthenticLinkedCpiReplay Percolator.Verify.AbstractAuthenticLinkedCommitOther
open Percolator.Verify.AbstractAuthenticLinkedCommit Percolator.Verify.AbstractAuthenticLinkedMidInv
open Percolator.Verify.AbstractAuthenticLinkedCpiCommon

theorem core_pool_cpi7_commit {w : TypedWorld} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {modId : Pubkey} {hCpi : VerifyCpiHandler}
    {cpiStart u cpiEnd : SvmState} {call : CpiCallArgs} {buf amt : Ptr} {j2 : Fin 10} {mPre : ChainAcct}
    (isWithdraw isBuf : Bool) (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ j : Fin 10, ((txAccSpecs c metas sg)[j.val]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le j.isLt hLen)).isDup = false)
    (hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (hJ2 : j2.val ≠ 3 ∧ j2.val ≠ 4 ∧ j2.val ≠ 5 ∧ j2.val ≠ 6 ∧ j2.val ≠ 7 ∧ j2.val ≠ 8)
    (hCoreKey : (metas[9]'(by omega)).key = w.progId)
    (hFr : MemStackOr (serializeLinkedCoreTx w.progId c metas sg ix modId hCpi) cpiStart (fun x =>
      let specs := txAccSpecs c metas sg
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
        (specs[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
        (specs[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x))
    (hHi : cpiStart.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hBuf : buf.toNat + 560 ≤ STACK_MEM_HI.toNat)
    (hWire : let specs := txAccSpecs c metas sg
      CpiInvokeSpec cpiStart u call (accPtr ACC_MEM_LO specs 9) ⟨buf + 544, 9⟩
        [(accPtr ACC_MEM_LO specs 3, 1, 0), (accPtr ACC_MEM_LO specs 4, 1, 0),
         (accPtr ACC_MEM_LO specs j2.val, 0, 1), (accPtr ACC_MEM_LO specs 5, 1, 0),
         (accPtr ACC_MEM_LO specs 6, 0, 0), (accPtr ACC_MEM_LO specs 7, 1, 0),
         (accPtr ACC_MEM_LO specs 8, 0, 0)]
        [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs j2.val,
         accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7,
         accPtr ACC_MEM_LO specs 8])
    (hUCpi : u.cpiHandler = calleeLinkedProgramCpiHandler w.progId Core.dispatch defaultCpiHandler)
    (hULk : u.linkedCalleeProgs = [pubkeyToBytes w.progId]) (hUAlloc : u.txDataAllocated = 0)
    (hPriv : cpiStart.callerSlotPrivileges =
      (serializeLinkedCoreTx w.progId c metas sg ix modId hCpi).callerSlotPrivileges)
    (hOp : u.mem (call.inv u).dataPtr =
      if isWithdraw then (if isBuf then IxOp.withdrawBuffer else IxOp.withdrawInsurance)
      else (if isBuf then IxOp.depositBuffer else IxOp.depositInsurance))
    (hAmt : memReadU64 u.mem ((call.inv u).dataPtr + 1) = amt)
    (hSys : sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen u = .ok 0 cpiEnd)
    (hInv : w.Inv c) (hOwn0 : (c.acctOrEmpty (metas[0]'(by omega)).key).owner = modId)
    (hOwn1 : (c.acctOrEmpty (metas[1]'(by omega)).key).owner = modId)
    (hModNeCore : modId ≠ w.progId) (hModNeSpl : modId ≠ splTokenProgId)
    (hMktPre : c.accts (metas[4]'(by omega)).key = some mPre) (hMktDex : (mktOf mPre).dex = w.dexKey)
    (hSigCpi : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas
      [(metas[j2.val]'(by omega)).key])
    (hDexScope : ∀ bump : UInt8, w.vaultSeedDomain (pda3SeedsBytes TAG_DEX_VAULT w.dexKey bump)) :
    let cMid := commitTx c metas sg cpiStart
    let c' := commitTx c metas sg cpiEnd
    let k (j : Fin 10) : Pubkey := (metas[j.val]'(by omega)).key
    w.Inv c' ∧ w.Frozen c c' ∧
    k 3 = w.dexKey ∧ k 7 = w.vaultKey ∧ (c.acctOrEmpty (k 5)).owner = splTokenProgId ∧
    (∃ mPost, c'.accts (k 4) = some mPost ∧ mPost.owner = mPre.owner ∧ mPost.data.size = mPre.data.size ∧
      mktOf mPost =
        if isWithdraw then
          if isBuf then { mktOf mPre with buffer := (mktOf mPre).buffer - amt }
          else { mktOf mPre with insurance := (mktOf mPre).insurance - amt }
        else
          if isBuf then { mktOf mPre with buffer := (mktOf mPre).buffer + amt }
          else { mktOf mPre with insurance := (mktOf mPre).insurance + amt }) ∧
    (0 < amt ∧
      (isWithdraw = false → isBuf = false → (mktOf mPre).insurance.toNat + amt.toNat < 2 ^ 64) ∧
      (isWithdraw = false → isBuf = true → (mktOf mPre).buffer.toNat + amt.toNat < 2 ^ 64) ∧
      (isWithdraw = true → isBuf = false → amt ≤ (mktOf mPre).insurance) ∧
      (isWithdraw = true → isBuf = true → amt ≤ (mktOf mPre).buffer ∧
        (∀ dPre dPost, c.accts w.dexKey = some dPre → c'.accts w.dexKey = some dPost →
          dexOf dPost =
            { dexOf dPre with
              totalBuffer := (dexOf dPre).totalBuffer - amt
              vaultBalance := (dexOf dPre).vaultBalance - amt }) ∧
        (∀ vPre vPost, c.accts w.vaultKey = some vPre → c'.accts w.vaultKey = some vPost →
          vPost.data.size = 165 →
          byteArrayReadU32 vPost.data 109 = byteArrayReadU32 vPre.data 109))) ∧
    (∀ key, key ≠ k 3 → key ≠ k 4 → key ≠ k 5 → key ≠ k 7 → c'.accts key = cMid.accts key) := by
  intro cMid c' k
  obtain ⟨hInvMid, hFrzMid⟩ := cMid_preserves_inv bounds hLen hNd hW0 hW1 hFr hInv hOwn0 hOwn1 hModNeCore hModNeSpl
  obtain ⟨hAgB, _, hRes, hLenI, hInfosEq, hWrIdx, cs, cs', cs2', _, hSpecsEq, hPool2, hMem2, hEndMem⟩ :=
    committed_cpi7_replay isWithdraw isBuf bounds hLen hNd hW0 hW1 hJ2 hCoreKey hFr hHi hBuf hWire
      hUCpi hULk hUAlloc hOp hAmt hSys
  have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave w.progId
  have h22 := TypedToken2022Guard.defaultCpiHandler_token2022NoOwnerEscalation w.progId
  have hVOp := vaultOpsPres w
  let cpiMetas : List TxAccMeta :=
    [⟨k 3, true⟩, ⟨k 4, true⟩, ⟨k j2, false⟩, ⟨k 5, true⟩, ⟨k 6, false⟩, ⟨k 7, true⟩, ⟨k 8, false⟩]
  have hFinish {op : LiveOp} (hLens : Cpi7LensPreserved c metas sg hLen j2 cpiStart cs2')
      (hStep : StepFacts w (.live op) cMid (commitTx cMid cpiMetas [k j2] cs2')) :
      w.Inv c' ∧ w.Frozen c c' ∧ (∀ key, c'.accts key = (commitTx cMid cpiMetas [k j2] cs2').accts key) ∧
      (∀ key, key ≠ k 3 → key ≠ k 4 → key ≠ k 5 → key ≠ k 7 → c'.accts key = cMid.accts key) := by
    have hAgEmpty : AgaveTxBounds cMid cpiMetas [k j2] ByteArray.empty :=
      ⟨hAgB.1, hAgB.2.1, Nat.lt_of_le_of_lt
        (Nat.add_le_add_right (Nat.add_le_add_left (Nat.zero_le _) _) _) hAgB.2.2⟩
    have hEqA (key : Pubkey) : c'.accts key = (commitTx cMid cpiMetas [k j2] cs2').accts key :=
      committed_cpi7_commit_eq bounds hLen hNd hW0 hW1 hJ2 hFr hHi hWire hPriv hRes hLenI hInfosEq
        hWrIdx hSpecsEq hAgEmpty hMem2 hEndMem hLens key
    have hInv' : w.Inv c' := by
      have hI := hStep.1
      unfold TypedWorld.Inv TypedChainGlobalInvAt at hI ⊢
      simpa only [hEqA] using hI
    have hFrz' : w.Frozen c c' := by
      have hF : w.Frozen cMid c' := by
        have hF0 := hStep.2.1
        unfold TypedWorld.Frozen AuthFrozen at hF0 ⊢
        simpa only [hEqA] using hF0
      exact AuthFrozen.trans hFrzMid hF
    refine ⟨hInv', hFrz', hEqA, fun key h3 h4 h5 h7 => ?_⟩
    rw [hEqA key]
    have hRO : metaIsWritable cpiMetas key = false := by
      unfold metaIsWritable
      simp [cpiMetas, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h7]
    exact commitTx_readOnly_eq cMid cpiMetas [k j2] cs2' hRO
  have hNe40 : k 4 ≠ k 0 := txAccSpecs_nonDup_key_ne c metas sg (by omega) (by omega) (by decide) (hNd 4) (hNd 0)
  have hNe41 : k 4 ≠ k 1 := txAccSpecs_nonDup_key_ne c metas sg (by omega) (by omega) (by decide) (hNd 4) (hNd 1)
  obtain ⟨mMid, hmMid, _, hmDat, _⟩ := (cMid_accts_other bounds hLen hNd hFr hNe40 hNe41).1 mPre hMktPre
  cases isWithdraw with
  | false =>
    cases isBuf with
    | false =>
      dsimp only [Bool.false_eq_true, ↓reduceIte] at hPool2 hAgB ⊢
      obtain ⟨b, hAuth, hPos, hLink, _, _, hPre, hPost, hNoWrap⟩ :=
        handleDepositInsurance_gen_noWrap hAgB hPol w.hProgNe2022 hPool2
      rw [byteArrayReadU64_ix9] at hPos hPost hNoWrap
      obtain ⟨hK3, hK7, hOwn5, hLens, mPost, hmPost, hmPO, hmPS, hmPR, _⟩ :=
        cpi7_common_facts bounds hLen hNd hW0 hW1 hJ2 hFr hInvMid hMktPre hMktDex (Or.inl ⟨rfl, rfl⟩)
          b hAuth hLink hPre hPost
      have hSt := hVOp.depositInsurance cMid cpiMetas [k j2] _ defaultCpiHandler cs2'
        hAgB hInvMid hPol h22 hSigCpi hPool2 (fun h => by cases h)
      obtain ⟨hInv', hFrz', hEqA, hOth⟩ := hFinish hLens hSt
      have hNW : (mktOf mPre).insurance.toNat + amt.toNat < 2 ^ 64 := by
        have hB1 : b.acct 1 = mMid := acctOrEmpty_eq_of_lookup hmMid
        rw [hB1, hmDat] at hNoWrap
        exact hNoWrap
      exact ⟨hInv', hFrz', hK3, hK7, hOwn5, ⟨mPost, (hEqA (k 4)).trans hmPost, hmPO, hmPS, hmPR⟩,
        ⟨hPos, fun _ _ => hNW, fun _ h => Bool.noConfusion h,
          fun h _ => Bool.noConfusion h, fun h _ => Bool.noConfusion h⟩, hOth⟩
    | true =>
      dsimp only [Bool.false_eq_true, ↓reduceIte] at hPool2 hAgB ⊢
      obtain ⟨b, hAuth, hPos, hLink, _, _, hPre, hPost, hNoWrap⟩ :=
        handleDepositBuffer_gen_noWrap hAgB hPol w.hProgNe2022 hPool2
      rw [byteArrayReadU64_ix9] at hPos hPost hNoWrap
      obtain ⟨hK3, hK7, hOwn5, hLens, mPost, hmPost, hmPO, hmPS, hmPR, _⟩ :=
        cpi7_common_facts bounds hLen hNd hW0 hW1 hJ2 hFr hInvMid hMktPre hMktDex (Or.inl ⟨rfl, rfl⟩)
          b hAuth hLink hPre hPost
      have hSt := hVOp.depositBuffer cMid cpiMetas [k j2] _ defaultCpiHandler cs2'
        hAgB hInvMid hPol h22 hSigCpi hPool2 (fun h => by cases h)
      obtain ⟨hInv', hFrz', hEqA, hOth⟩ := hFinish hLens hSt
      have hNW : (mktOf mPre).buffer.toNat + amt.toNat < 2 ^ 64 := by
        have hB1 : b.acct 1 = mMid := acctOrEmpty_eq_of_lookup hmMid
        rw [hB1, hmDat] at hNoWrap
        exact hNoWrap
      exact ⟨hInv', hFrz', hK3, hK7, hOwn5, ⟨mPost, (hEqA (k 4)).trans hmPost, hmPO, hmPS, hmPR⟩,
        ⟨hPos, fun _ h => Bool.noConfusion h, fun _ _ => hNW,
          fun h _ => Bool.noConfusion h, fun h _ => Bool.noConfusion h⟩, hOth⟩
  | true =>
    cases isBuf with
    | false =>
      dsimp only [Bool.false_eq_true, ↓reduceIte] at hPool2 hAgB ⊢
      obtain ⟨b, hAuth, hLink, _, _, hPos, hLe, _, _, hPre, hPost⟩ :=
        handleWithdrawInsurance_gen hAgB hPol w.hProgNe2022 hPool2
      rw [byteArrayReadU64_ix9] at hPos hLe hPost
      obtain ⟨hK3, hK7, hOwn5, hLens, mPost, hmPost, hmPO, hmPS, hmPR, _⟩ :=
        cpi7_common_facts bounds hLen hNd hW0 hW1 hJ2 hFr hInvMid hMktPre hMktDex (Or.inr ⟨rfl, rfl⟩)
          b hAuth hLink hPre hPost
      have hSt := hVOp.withdrawInsurance cMid cpiMetas [k j2] _ defaultCpiHandler cs2'
        hAgB hInvMid hPol h22 hSigCpi hPool2 (fun _ _ bump => by
          have hK3' : k 3 = w.dexKey := hK3
          change w.vaultSeedDomain (pda3SeedsBytes TAG_DEX_VAULT (k 3) bump)
          rw [hK3']
          exact hDexScope bump)
      obtain ⟨hInv', hFrz', hEqA, hOth⟩ := hFinish hLens hSt
      have hLe' : amt ≤ (mktOf mPre).insurance := by
        have hB1 : b.acct 1 = mMid := acctOrEmpty_eq_of_lookup hmMid
        have hStRd : Market.readBytes (b.acct 1).data = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
        rw [← hStRd, hB1, hmDat] at hLe
        exact hLe
      exact ⟨hInv', hFrz', hK3, hK7, hOwn5, ⟨mPost, (hEqA (k 4)).trans hmPost, hmPO, hmPS, hmPR⟩,
        ⟨hPos, fun h _ => Bool.noConfusion h, fun h _ => Bool.noConfusion h,
          fun _ _ => hLe', fun _ h => Bool.noConfusion h⟩, hOth⟩
    | true =>
      dsimp only [Bool.false_eq_true, ↓reduceIte] at hPool2 hAgB ⊢
      obtain ⟨b, hAuth, hLink, _, _, hPos, hLe, _, _, hPre, hPost⟩ :=
        handleWithdrawBuffer_gen hAgB hPol w.hProgNe2022 hPool2
      rw [byteArrayReadU64_ix9] at hPos hLe hPost
      obtain ⟨hK3, hK7, hOwn5, hLens, mPost, hmPost, hmPO, hmPS, hmPR, hDexP⟩ :=
        cpi7_common_facts bounds hLen hNd hW0 hW1 hJ2 hFr hInvMid hMktPre hMktDex (Or.inr ⟨rfl, rfl⟩)
          b hAuth hLink hPre hPost
      have hSt := hVOp.withdrawBuffer cMid cpiMetas [k j2] _ defaultCpiHandler cs2'
        hAgB hInvMid hPol h22 hSigCpi hPool2 (fun _ _ bump => by
          have hK3' : k 3 = w.dexKey := hK3
          change w.vaultSeedDomain (pda3SeedsBytes TAG_DEX_VAULT (k 3) bump)
          rw [hK3']
          exact hDexScope bump)
      obtain ⟨hInv', hFrz', hEqA, hOth⟩ := hFinish hLens hSt
      have hLe' : amt ≤ (mktOf mPre).buffer := by
        have hB1 : b.acct 1 = mMid := acctOrEmpty_eq_of_lookup hmMid
        have hStRd : Market.readBytes (b.acct 1).data = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
        rw [← hStRd, hB1, hmDat] at hLe
        exact hLe
      exact ⟨hInv', hFrz', hK3, hK7, hOwn5, ⟨mPost, (hEqA (k 4)).trans hmPost, hmPO, hmPS, hmPR⟩,
        ⟨hPos, fun h _ => Bool.noConfusion h, fun h _ => Bool.noConfusion h,
          fun _ h => Bool.noConfusion h, fun _ _ => ⟨hLe',
            fun dPre dPost hD1 hD2 => by
              have hK3' : k 3 = w.dexKey := hK3
              have hD2' : (commitTx cMid cpiMetas [k j2] cs2').accts (k 3) = some dPost := by
                rw [← hEqA (k 3), hK3']
                exact hD2
              exact hDexP dPre dPost hD1 hD2',
            fun vPre vPost hV1 hV2 hVSz => by
              have hK7' : k 7 = w.vaultKey := hK7
              obtain ⟨_, vA, _, _, _, _, hvA, hVi, _, _, _, _, _, _⟩ := id hInvMid
              have hV2' : (commitTx cMid cpiMetas [k j2] cs2').accts (k 7) = some vPost := by
                rw [← hEqA (k 7), hK7']
                exact hV2
              have hML7 : cpiMetas.length = 7 := rfl
              have hTok : (cpiMetas[6]'(by omega)).key = splTokenProgId :=
                hAuth.vaultOwner.symm.trans (by
                  change (cMid.acctOrEmpty (k 7)).owner = splTokenProgId
                  rw [hK7', acctOrEmpty_eq_of_lookup hvA]
                  exact hVi.1)
              have hW5 : metaIsWritable cpiMetas (cpiMetas[5]'(by omega)).key = true :=
                List.any_eq_true.mpr ⟨⟨k 7, true⟩, by simp [cpiMetas], by simp [cpiMetas]⟩
              have hVSzMid : (cMid.acctOrEmpty (cpiMetas[5]'(by omega)).key).data.size = 165 := by
                change (cMid.acctOrEmpty (k 7)).data.size = 165
                rw [hK7', acctOrEmpty_eq_of_lookup hvA]
                exact hVi.2.1
              have hNe (i j : Fin 10) (hne : i.val ≠ j.val) : k i ≠ k j :=
                txAccSpecs_nonDup_key_ne c metas sg (by omega) (by omega) hne (hNd i) (hNd j)
              have hNodup : (cpiMetas.map TxAccMeta.key).Nodup := by
                simp only [cpiMetas, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
                  List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
                exact ⟨⟨hNe 3 4 (by decide), hNe 3 j2 (Ne.symm hJ2.1), hNe 3 5 (by decide),
                  hNe 3 6 (by decide), hNe 3 7 (by decide), hNe 3 8 (by decide)⟩,
                  ⟨hNe 4 j2 (Ne.symm hJ2.2.1), hNe 4 5 (by decide), hNe 4 6 (by decide),
                    hNe 4 7 (by decide), hNe 4 8 (by decide)⟩,
                  ⟨hNe j2 5 hJ2.2.2.1, hNe j2 6 hJ2.2.2.2.1, hNe j2 7 hJ2.2.2.2.2.1,
                    hNe j2 8 hJ2.2.2.2.2.2⟩,
                  ⟨hNe 5 6 (by decide), hNe 5 7 (by decide), hNe 5 8 (by decide)⟩,
                  ⟨hNe 6 7 (by decide), hNe 6 8 (by decide)⟩, hNe 7 8 (by decide)⟩
              have hCNd : ∀ j : Fin 7, ((txAccSpecs cMid cpiMetas [k j2])[j.val]'(by
                rw [txAccSpecs_length]
                omega)).isDup = false := fun j => by
                have hEq := AbstractAuthenticLinkedMemEq.txAccSpecs_of_nodup cMid cpiMetas [k j2] []
                  cpiMetas hNodup
                change ((txAccSpecsAux cMid cpiMetas [k j2] [] cpiMetas)[j.val]'_).isDup = false
                simp only [hEq, List.getElem_map]
              have hIx9 : (ByteArray.mk (#[IxOp.withdrawBuffer] ++ (u64ToLeBytes amt).toArray)).size = 9 := by
                change (#[IxOp.withdrawBuffer] ++ (u64ToLeBytes amt).toArray).size = 9
                rw [Array.size_append, List.size_toArray]
                rfl
              have hNn := TypedAuthenticVaultNn.handleWithdrawBuffer_vault_nn hAgB (Nat.le_of_eq hML7.symm)
                hIx9 hCNd hTok hW5 hVSzMid hPool2 vPost hV2' hVSz
              obtain ⟨vMid, hvMid, _, hvMidD, _⟩ :=
                (cMid_accts_other bounds hLen hNd hFr (hNe 7 0 (by decide)) (hNe 7 1 (by decide))).1
                  vPre (hK7'.symm ▸ hV1)
              have hVMidEq : cMid.acctOrEmpty (cpiMetas[5]'(by omega)).key = vMid :=
                acctOrEmpty_eq_of_lookup hvMid
              rw [hVMidEq, hvMidD] at hNn
              exact hNn⟩⟩, hOth⟩

end Percolator.Verify.AbstractAuthenticLinkedCpiPost
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticLinkedCpiPost."
