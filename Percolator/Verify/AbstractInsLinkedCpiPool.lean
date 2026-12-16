import Percolator.Verify.AbstractInsLinkedCpiRefine
import LeanSVM.Verify.Hygiene

/-!
`AbsRel`-level replay of all four `InsuranceModule` linked Core pool CPIs (Issue #176).

`linked_pool_cpi7_refines` takes the wire premises of `AbstractAuthenticLinkedCpiPost.core_pool_cpi7_commit` but
no `TypedWorld` invariant: from `AbsRel coreId c w` it derives that the committed chain after a linked Core
Op 8 / 9 / 24 / 25 CPI relates to a world `w'` reached from `w` by the exact top-level `AbstractPoolStep`
(`depositInsurance`, `withdrawInsurance`, `depositBuffer`, `withdrawBuffer`), with every key outside the four
Core / SPL accounts equal to the pre-CPI commit.
-/
namespace Percolator.Verify.AbstractInsLinkedCpiPool

open LeanSVM LeanSVM.Verify LeanSVM.Verify.AgaveAuto LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractVaultSpecs Percolator.Verify.TypedVaultWire
open Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractAuthenticLinkedCpiReplay Percolator.Verify.AbstractAuthenticLinkedCommitOther
open Percolator.Verify.AbstractAuthenticLinkedCommit Percolator.Verify.AbstractAuthenticLinkedMidInv
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCorePoolBridge
open Percolator.Verify.AbstractCorePoolOps Percolator.Verify.AbstractInsLinkedCpiRefine

private theorem tok_of_vault {progId : Pubkey} {c : AccountDb} {w : AbstractWorld} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix progId 7} {vBal : Nat}
    (hR : AbsRel progId c w) (hAuth : Authorization b vaultSlots)
    (hV : w.splBalances (b.key 5) = some vBal) : b.key 6 = splTokenProgId := by
  obtain ⟨aV, haV, hVInit, _⟩ := (hR.splRel (b.key 5) vBal).mp hV
  have hB5 : b.acct 5 = aV := acctOrEmpty_eq_of_lookup haV
  exact hAuth.vaultOwner.symm.trans (by
    change (b.acct 5).owner = splTokenProgId
    rw [hB5]
    exact hVInit.1)

/-- **Linked Core pool CPI as a top-level pool step over `AbsRel`** (Core Ops 8 / 9 / 24 / 25). -/
theorem linked_pool_cpi7_refines {coreId modId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {cpiStart u cpiEnd : SvmState}
    {call : CpiCallArgs} {buf amt : Ptr} {j2 : Fin 10} {w : AbstractWorld} (isWithdraw isBuf : Bool)
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ j : Fin 10, ((txAccSpecs c metas sg)[j.val]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le j.isLt hLen)).isDup = false)
    (hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (hJ2 : j2.val ≠ 3 ∧ j2.val ≠ 4 ∧ j2.val ≠ 5 ∧ j2.val ≠ 6 ∧ j2.val ≠ 7 ∧ j2.val ≠ 8)
    (hCoreKey : (metas[9]'(by omega)).key = coreId)
    (hFr : MemStackOr (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) cpiStart (fun x =>
      let specs := txAccSpecs c metas sg
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
        (specs[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
        (specs[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x))
    (hHi : cpiStart.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hBuf : buf.toNat + 560 ≤ STACK_MEM_HI.toNat)
    (hWire : let specs := txAccSpecs c metas sg
      CpiInvokeSpec cpiStart u call (accPtr ACC_MEM_LO specs 9) ⟨buf + 544, 9⟩
        [(accPtr ACC_MEM_LO specs 3, 1, 0), (accPtr ACC_MEM_LO specs 4, 1, 0),
         (accPtr ACC_MEM_LO specs j2.val, 0, 1), (accPtr ACC_MEM_LO specs 5, 1, 0),
         (accPtr ACC_MEM_LO specs 6, 0, 0), (accPtr ACC_MEM_LO specs 7, 1, 0),
         (accPtr ACC_MEM_LO specs 8, 0, 0)]
        [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs j2.val,
         accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7,
         accPtr ACC_MEM_LO specs 8])
    (hUCpi : u.cpiHandler = calleeLinkedProgramCpiHandler coreId Core.dispatch defaultCpiHandler)
    (hULk : u.linkedCalleeProgs = [pubkeyToBytes coreId]) (hUAlloc : u.txDataAllocated = 0)
    (hPriv : cpiStart.callerSlotPrivileges =
      (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).callerSlotPrivileges)
    (hOp : u.mem (call.inv u).dataPtr =
      if isWithdraw then (if isBuf then IxOp.withdrawBuffer else IxOp.withdrawInsurance)
      else (if isBuf then IxOp.depositBuffer else IxOp.depositInsurance))
    (hAmt : memReadU64 u.mem ((call.inv u).dataPtr + 1) = amt)
    (hSys : sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen u = .ok 0 cpiEnd)
    (hR : AbsRel coreId c w) (hOwn0 : (c.acctOrEmpty (metas[0]'(by omega)).key).owner = modId)
    (hOwn1 : (c.acctOrEmpty (metas[1]'(by omega)).key).owner = modId)
    (hNeCore : modId ≠ coreId) (hNeSpl : modId ≠ splTokenProgId) (hNe22 : coreId ≠ splToken2022ProgId)
    (hVaultSpl : ∀ d, w.dex (metas[3]'(by omega)).key = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal) :
    let cMid := commitTx c metas sg cpiStart
    let c' := commitTx c metas sg cpiEnd
    let k (j : Fin 10) : Pubkey := (metas[j.val]'(by omega)).key
    ∃ w', AbsRel coreId c' w' ∧ AbstractPoolStep w w' ∧
      (∀ key, key ≠ k 3 → key ≠ k 4 → key ≠ k 5 → key ≠ k 7 → c'.accts key = cMid.accts key) := by
  intro cMid c' k
  have hRMid : AbsRel coreId cMid w := absRel_cMid bounds hLen hNd hW0 hW1 hFr hR hOwn0 hOwn1 hNeCore hNeSpl
  obtain ⟨hAgB, _, hRes, hLenI, hInfosEq, hWrIdx, cs, cs', cs2', _, hSpecsEq, hPool2, hMem2, hEndMem⟩ :=
    committed_cpi7_replay isWithdraw isBuf bounds hLen hNd hW0 hW1 hJ2 hCoreKey hFr hHi hBuf hWire
      hUCpi hULk hUAlloc hOp hAmt hSys
  have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave coreId
  let cpiMetas : List TxAccMeta :=
    [⟨k 3, true⟩, ⟨k 4, true⟩, ⟨k j2, false⟩, ⟨k 5, true⟩, ⟨k 6, false⟩, ⟨k 7, true⟩, ⟨k 8, false⟩]
  have hAgEmpty : AgaveTxBounds cMid cpiMetas [k j2] ByteArray.empty :=
    ⟨hAgB.1, hAgB.2.1, Nat.lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.zero_le _) _) _) hAgB.2.2⟩
  have hEqOf (hL : Cpi7LensPreserved c metas sg hLen j2 cpiStart cs2') (key : Pubkey) :
      c'.accts key = (commitTx cMid cpiMetas [k j2] cs2').accts key :=
    committed_cpi7_commit_eq bounds hLen hNd hW0 hW1 hJ2 hFr hHi hWire hPriv hRes hLenI hInfosEq
      hWrIdx hSpecsEq hAgEmpty hMem2 hEndMem hL key
  cases isWithdraw with
  | false =>
    cases isBuf with
    | false =>
      dsimp only [Bool.false_eq_true, ↓reduceIte] at hPool2 hAgB
      obtain ⟨b, hAuth, hPos, hLink, hSt, _, hPre, hPost, hNoWrap⟩ :=
        handleDepositInsurance_gen_noWrap hAgB hPol hNe22 hPool2
      obtain ⟨vBal, sBal', hR', hD, hM, hV', hDV, hNe, hVNW, hSrc, hCon⟩ :=
        market_deposit_commit hRMid b hVaultSpl hAuth hPre hPost rfl rfl
      obtain ⟨hEqA, hOth⟩ := cpi7_finish bounds hLen hNd hW0 hW1 hJ2 hFr (Or.inl ⟨rfl, rfl⟩) b hPre hPost
        (tok_of_vault hRMid hAuth hV') hEqOf
      exact ⟨_, absRel_of_accts_eq hR' hEqA rfl,
        .mk (op := .depositInsurance (b.key 0) (b.key 1) (b.key 3) (b.key 5) _)
          ⟨dexOf (b.acct 0), mktOf (b.acct 1), vBal, sBal', hD, hM, hV',
            (congrArg Market.dex hPre.stRead).trans hLink, hDV, hNe,
            hSt.imp (fun h => (congrArg Market.status hPre.stRead).trans h)
              (fun h => (congrArg Market.status hPre.stRead).trans h),
            UInt64.lt_iff_toNat_lt.mp hPos, hNoWrap, hVNW, hSrc, hCon, rfl⟩, hOth⟩
    | true =>
      dsimp only [Bool.false_eq_true, ↓reduceIte] at hPool2 hAgB
      obtain ⟨b, hAuth, hPos, hLink, hSt, _, hPre, hPost, hNoWrap⟩ :=
        handleDepositBuffer_gen_noWrap hAgB hPol hNe22 hPool2
      obtain ⟨vBal, sBal', hR', hD, hM, hV', hDV, hNe, hVNW, hSrc, hCon⟩ :=
        market_deposit_commit hRMid b hVaultSpl hAuth hPre hPost rfl rfl
      obtain ⟨hEqA, hOth⟩ := cpi7_finish bounds hLen hNd hW0 hW1 hJ2 hFr (Or.inl ⟨rfl, rfl⟩) b hPre hPost
        (tok_of_vault hRMid hAuth hV') hEqOf
      exact ⟨_, absRel_of_accts_eq hR' hEqA rfl,
        .mk (op := .depositBuffer (b.key 0) (b.key 1) (b.key 3) (b.key 5) _)
          ⟨dexOf (b.acct 0), mktOf (b.acct 1), vBal, sBal', hD, hM, hV',
            (congrArg Market.dex hPre.stRead).trans hLink, hDV, hNe,
            hSt.imp (fun h => (congrArg Market.status hPre.stRead).trans h)
              (fun h => (congrArg Market.status hPre.stRead).trans h),
            UInt64.lt_iff_toNat_lt.mp hPos, hNoWrap, hVNW, hSrc, hCon, rfl⟩, hOth⟩
  | true =>
    cases isBuf with
    | false =>
      dsimp only [Bool.false_eq_true, ↓reduceIte] at hPool2 hAgB
      obtain ⟨b, hAuth, hLink, _, _, hPos, hLe, _, hVLe, hPre, hPost⟩ :=
        handleWithdrawInsurance_gen hAgB hPol hNe22 hPool2
      obtain ⟨vBal, dBal', hR', hD, hM, hV', hDV, hNe, hSLe, hDst, hCon⟩ :=
        market_withdraw_commit hRMid b hVaultSpl hAuth hPre hPost rfl rfl
      obtain ⟨hEqA, hOth⟩ := cpi7_finish bounds hLen hNd hW0 hW1 hJ2 hFr (Or.inr ⟨rfl, rfl⟩) b hPre hPost
        (tok_of_vault hRMid hAuth hV') hEqOf
      have hMeq : mktOf (b.acct 1) = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
      exact ⟨_, absRel_of_accts_eq hR' hEqA rfl,
        .mk (op := .withdrawInsurance (b.key 0) (b.key 1) (b.key 3) (b.key 5) _)
          ⟨dexOf (b.acct 0), mktOf (b.acct 1), vBal, dBal', hD, hM, hV',
            (congrArg Market.dex hPre.stRead).trans hLink, hDV, hNe, UInt64.lt_iff_toNat_lt.mp hPos,
            UInt64.le_iff_toNat_le.mp (hMeq.symm ▸ hLe), hVLe, hSLe, hDst, hCon, rfl⟩, hOth⟩
    | true =>
      dsimp only [Bool.false_eq_true, ↓reduceIte] at hPool2 hAgB
      obtain ⟨b, hAuth, hLink, _, _, hPos, hLe, _, hVLe, hPre, hPost⟩ :=
        handleWithdrawBuffer_gen hAgB hPol hNe22 hPool2
      obtain ⟨vBal, dBal', hR', hD, hM, hV', hDV, hNe, hSLe, hDst, hCon⟩ :=
        market_withdraw_commit hRMid b hVaultSpl hAuth hPre hPost rfl rfl
      obtain ⟨hEqA, hOth⟩ := cpi7_finish bounds hLen hNd hW0 hW1 hJ2 hFr (Or.inr ⟨rfl, rfl⟩) b hPre hPost
        (tok_of_vault hRMid hAuth hV') hEqOf
      have hMeq : mktOf (b.acct 1) = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
      exact ⟨_, absRel_of_accts_eq hR' hEqA rfl,
        .mk (op := .withdrawBuffer (b.key 0) (b.key 1) (b.key 3) (b.key 5) _)
          ⟨dexOf (b.acct 0), mktOf (b.acct 1), vBal, dBal', hD, hM, hV',
            (congrArg Market.dex hPre.stRead).trans hLink, hDV, hNe, UInt64.lt_iff_toNat_lt.mp hPos,
            UInt64.le_iff_toNat_le.mp (hMeq.symm ▸ hLe), hVLe, hSLe, hDst, hCon, rfl⟩, hOth⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsLinkedCpiPool."
end Percolator.Verify.AbstractInsLinkedCpiPool
