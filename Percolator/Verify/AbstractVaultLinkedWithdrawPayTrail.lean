import Percolator.Verify.AbstractVaultLinkedWithdrawPayList
import Percolator.Verify.AbstractVaultLinkedWithdrawListTrail
import Percolator.Verify.AbstractVaultLinkedWithdrawTrailPath
import Percolator.Verify.AbstractVaultLinkedWithdrawTrailCfg
import LeanSVM.Verify.Hygiene

/-!
The paying branch of the compiled `PercolatorVault` Op 3 with trailing market accounts (Issue #176).

`withdraw_pay_trail` is `AbstractVaultLinkedWithdrawPayList.withdraw_pay_list` for any number of accounts:
the payment CPI passes the seven Core accounts and the `nm` trailing accounts at serialized slots
`11 .. 11 + nm` read-only. The trailing slots are non-duplicate and their cursor path is read from the run
(`trail_checked`), the wire is `AbstractShareLedgerVaultWithdraw.withdraw_cpi_wire_trail`, and the Core side
is `list_collateral_withdraw_trail`.
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdrawPayTrail




open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.AgaveAuto LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.PercolatorVault Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractVaultQueueCpiPriv Percolator.Verify.AbstractVaultQueueNiReadback
open Percolator.Verify.AbstractShareLedgerVaultWithdraw
open Percolator.Verify.AbstractAuthenticModuleSlotRead
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractCoreStep
open Percolator.Verify.AbstractInsLinkedCpiRefine Percolator.Verify.AbstractLinkedCpi7Bridge
open Percolator.Verify.AbstractLinkedCoreClock Percolator.Verify.AbstractVaultLinkedDepositTx
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal Percolator.Verify.AbstractVaultQueueLiveStagePriv
open Percolator.Verify.AbstractVaultLinkedWithdrawPre Percolator.Verify.AbstractVaultLinkedWithdrawCpi
open Percolator.Verify.AbstractVaultLinkedWithdrawRefine
open Percolator.Verify.AbstractCompShares Percolator.Verify.AbstractCoreShareFrame
open Percolator.Verify.AbstractAuthenticLinkedCommitPrims Percolator.Verify.AbstractLinkedCpiListSpec
open Percolator.Verify.AbstractShareLedgerVaultTakeover
open Percolator.Verify.AbstractVaultLinkedWithdrawMid Percolator.Verify.AbstractVaultLinkedWithdrawMidRel
open Percolator.Verify.AbstractVaultLinkedWithdrawLens Percolator.Verify.AbstractVaultLinkedWithdrawListRefine
open Percolator.Verify.AbstractVaultLinkedWithdrawListTrail Percolator.Verify.AbstractVaultLinkedWithdrawTrailPath
open Percolator.Verify.AbstractVaultLinkedWithdrawTrailCfg

/-- The trailing CPI accounts: serialized slots `11 .. 11 + n`, read-only, not signers. -/
def trailAcs (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (n : Nat) : List CpiAcc :=
  (List.range' 11 n).map fun j => ⟨accPtr ACC_MEM_LO (txAccSpecs c metas sg) j, metaKeyOrZero metas j, false, false⟩

theorem withdraw_pay_trail {coreId vaultId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {w : AbstractWorld} {a : Accs} {uB2 tC : SvmState}
    {payout nm : UInt64} {mk : AccountView} {bump : UInt8}
    (hR : AbsRel coreId c w) (bounds : AgaveTxBounds c metas sg ix)
    (hNeCore : vaultId ≠ coreId) (hNeSpl : vaultId ≠ splTokenProgId) (hNe22 : coreId ≠ splToken2022ProgId)
    (hFit : 11 + nm.toNat ≤ metas.length) (hCore10 : metaKeyOrZero metas 10 = coreId)
    (hV : SingleDexHasVaultSpl coreId c (metaKeyOrZero metas 4))
    (hNdAll : ∀ (k : Nat) (hk : k < 11), ((txAccSpecs c metas sg)[k]'(by
      rw [txAccSpecs_length]
      omega)).isDup = false)
    (hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (hOwn0 : (c.acctOrEmpty (metas[0]'(by omega)).key).owner = vaultId)
    (hOwn1 : (c.acctOrEmpty (metas[1]'(by omega)).key).owner = vaultId)
    (edx : a.dex = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) (epfl : a.vaultPfl = accPtr ACC_MEM_LO
      (txAccSpecs c metas sg) 5)
    (eauth : a.vaultAuthPda = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 6) (ed : a.destTok = accPtr ACC_MEM_LO
      (txAccSpecs c metas sg) 3)
    (emt : a.mint = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 7) (edv : a.dexVault = accPtr ACC_MEM_LO
      (txAccSpecs c metas sg) 8)
    (etp : a.tokProg = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 9) (epr : a.percProg = accPtr ACC_MEM_LO
      (txAccSpecs c metas sg) 10)
    (hKeep : MidKeep c metas sg
      (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)) uB2)
    (hH : uB2.cpiHandler = linkedCoreClock coreId c) (hL : uB2.linkedCalleeProgs = [pubkeyToBytes coreId])
    (hP : uB2.callerSlotPrivileges =
      (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)).callerSlotPrivileges)
    (hTx2 : uB2.txDataAllocated = 0) (hSpLo : 1265 ≤ uB2.stackSp.toNat)
    (hSpHi : uB2.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hMk : 0 < nm → mk = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 11)
    (hCpiRun : cpiVaultTransfer7 a.percProg (uB2.stackSp - 56) IxOp.withdrawCollateral payout
      (AccountView.keyPtr a.vault) bump 1 mk nm (stk7 a uB2) = .ok () tC) :
    ∃ w', AbsRel coreId (commitTx c metas sg tC) w' ∧ AbstractCoreStep w w' ∧
      ∀ track, CoreSep coreId track →
        sharesOf track (commitTx c metas sg tC) = sharesOf track (commitTx c metas sg (stk7 a uB2)) := by
  have hSL : (txAccSpecs c metas sg).length = metas.length := txAccSpecs_length c metas sg
  have hRoom : StackRoom uB2 56 := ⟨by omega, hSpHi⟩
  obtain ⟨t0, t1, t2, t3, t4, t5, t6⟩ := stk7_table a uB2 hRoom
  have hStkFr := stk7_frame a uB2 hRoom
  have hStkSp : (stk7 a uB2).stackSp = uB2.stackSp - 56 := rfl
  have hSub : (uB2.stackSp - 56).toNat = uB2.stackSp.toNat - 56 := u64_sub_toNat_noWrap (by
    change 56 ≤ uB2.stackSp.toNat
    omega)
  have hv := serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix vaultId (linkedCoreClock coreId c)
    bounds
  rw [edx] at t0
  rw [epfl] at t1
  rw [eauth] at t2
  rw [ed] at t3
  rw [emt] at t4
  rw [edv] at t5
  rw [etp] at t6
  have hHiS : (stk7 a uB2).stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hStkSp, hSub]
    omega
  have hRoomS : 1209 ≤ (stk7 a uB2).stackSp.toNat := by
    rw [hStkSp, hSub]
    omega
  have hLen3 : 3 ≤ metas.length := by omega
  have hNd3 : ∀ k (hk : k < 3),
      ((txAccSpecs c metas sg)[k]'(txAccSpecs_length c metas sg ▸ (by omega))).isDup = false :=
    fun k hk => hNdAll k (by omega)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hKeepS : MidKeep c metas sg
      (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)) (stk7 a uB2) :=
    fun x hx hD => (hStkFr x fun h => h.elim (fun lo => by omega) id).trans (hKeep x hx hD)
  have hOrd (i : Nat) (hi : i < 3) : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) i).toNat ≤ (accPtr ACC_MEM_LO
    (txAccSpecs c metas sg) 3).toNat := by
    rw [hv.accPtr_toNat (by omega), hv.accPtr_toNat (by omega)]
    have := accOffsetNat_mono (accs := txAccSpecs c metas sg) (by omega : i ≤ 3) (by omega)
    omega
  have g0 := geo bounds (by omega : 0 < metas.length) (hNdAll 0 (by decide))
  have g1 := geo bounds (by omega : 1 < metas.length) (hNdAll 1 (by decide))
  have g2 := geo bounds (by omega : 2 < metas.length) (hNdAll 2 (by decide))
  have g3 := geo bounds (by omega : 3 < metas.length) (hNdAll 3 (by decide))
  have a03 := apart bounds (by omega : 0 < metas.length) (by omega : 3 < metas.length) (by decide)
  have a13 := apart bounds (by omega : 1 < metas.length) (by omega : 3 < metas.length) (by decide)
  have a23 := apart bounds (by omega : 2 < metas.length) (by omega : 3 < metas.length) (by decide)
  have o0 := hOrd 0 (by decide)
  have o1 := hOrd 1 (by decide)
  have o2 := hOrd 2 (by decide)
  have hFar : ∀ x : Ptr, (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 3).toNat ≤ x.toNat →
      (stk7 a uB2).mem x =
        (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)).mem x :=
    fun x hx => hKeepS x (by omega) (by
      rw [keyOr (by omega : 0 < metas.length), keyOr (by omega : 1 < metas.length)]
      unfold WdDirty
      omega)
  have hWinJ (j : Nat) (hj : j < 11) : AccWindow (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j) := by
    have gj := geo bounds (by omega : j < metas.length) (hNdAll j hj)
    exact ⟨by omega, by omega⟩
  have windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      AccWindow ((stk7 a uB2).readU64 (uB2.stackSp - 56 + k)) := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact t0 ▸ hWinJ 4 (by decide)
    · exact t1 ▸ hWinJ 5 (by decide)
    · exact t2 ▸ hWinJ 6 (by decide)
    · exact t3 ▸ hWinJ 3 (by decide)
    · exact t4 ▸ hWinJ 7 (by decide)
    · exact t5 ▸ hWinJ 8 (by decide)
    · exact t6 ▸ hWinJ 9 (by decide)
  obtain ⟨hNm8, hNdT, hPath⟩ := trail_checked (modId := vaultId) (coreId := coreId)
    (hCpi := linkedCoreClock coreId c) bounds hFit hFar hMk hRoomS hHiS windows hCpiRun
  obtain ⟨buf, u, hWire0, hSigned, hScr, hOp⟩ := withdraw_cpi_wire_trail hRoomS hHiS windows hNm8
    (by simp) hPath hCpiRun
  have hSys := hSigned.run
  have hULk := (syscall_linked hCpiRun hSys).trans hL
  have hNdJ (j : Nat) (hj3 : 3 ≤ j) (hj : j < 11 + nm.toNat) :
      ((txAccSpecs c metas sg)[j]'(txAccSpecs_length c metas sg ▸ (by omega))).isDup = false := by
    by_cases h11 : j < 11
    · exact hNdAll j h11
    · exact hNdT j (by omega) hj
  have hAgJ (j : Nat) (hj3 : 3 ≤ j) (hj : j < 11 + nm.toNat) :=
    mid_slot_agree bounds hLen3 hNd3 hKeepS (j := j) (by omega) hj3 (hNdJ j hj3 hj)
  let tr := trailAcs c metas sg nm.toNat
  let acs := acs7 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5)
    (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 6) (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 3)
    (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 7) (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 8)
    (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 9) (metaKeyOrZero metas 4) (metaKeyOrZero metas 5)
    (metaKeyOrZero metas 6) (metaKeyOrZero metas 3) (metaKeyOrZero metas 7) (metaKeyOrZero metas 8)
    (metaKeyOrZero metas 9) ++ tr
  have hIdx : ∀ x ∈ acs, ∃ j, 3 ≤ j ∧ j < 11 + nm.toNat ∧
      x.view = accPtr ACC_MEM_LO (txAccSpecs c metas sg) j ∧ x.key = metaKeyOrZero metas j := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · simp only [acs7, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨4, by omega, by omega, rfl, rfl⟩
      · exact ⟨5, by omega, by omega, rfl, rfl⟩
      · exact ⟨6, by omega, by omega, rfl, rfl⟩
      · exact ⟨3, by omega, by omega, rfl, rfl⟩
      · exact ⟨7, by omega, by omega, rfl, rfl⟩
      · exact ⟨8, by omega, by omega, rfl, rfl⟩
      · exact ⟨9, by omega, by omega, rfl, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      have range := List.mem_range'_1.mp hj
      exact ⟨j, by omega, by omega, rfl, rfl⟩
  have hTr : ∀ x ∈ tr, x.w = false := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    rfl
  have hEnt : entriesOf acs = [(accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4, 1, 0), (accPtr ACC_MEM_LO
    (txAccSpecs c metas sg) 5, 1, 0),
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 6, 0, 1), (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 3, 1, 0),
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 7, 0, 0), (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 8, 1, 0),
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 9, 0, 0)] ++
      ((List.range' 11 nm.toNat).map (accPtr ACC_MEM_LO (txAccSpecs c metas sg))).map (fun v => (v, 0, 0)) := by
    simp [acs, tr, trailAcs, acs7, entriesOf, List.map_map, Function.comp_def]
  have hVw : viewsOf acs = [accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4, accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5,
      accPtr ACC_MEM_LO (txAccSpecs c metas sg) 6, accPtr ACC_MEM_LO (txAccSpecs c metas sg) 3,
      accPtr ACC_MEM_LO (txAccSpecs c metas sg) 7, accPtr ACC_MEM_LO (txAccSpecs c metas sg) 8,
      accPtr ACC_MEM_LO (txAccSpecs c metas sg) 9] ++ (List.range' 11 nm.toNat).map (accPtr ACC_MEM_LO
        (txAccSpecs c metas sg)) := by
    simp [acs, tr, trailAcs, acs7, viewsOf, List.map_map, Function.comp_def]
  have hWire1 : CpiInvokeSpec (stk7 a uB2) u ⟨buf, buf + 280, 7 + nm, buf + 1136 + 56, 1⟩ a.percProg
      ⟨buf + 1120, 9⟩
      ([((stk7 a uB2).readU64 (uB2.stackSp - 56 + 0), 1, 0), ((stk7 a uB2).readU64 (uB2.stackSp - 56 + 8), 1, 0),
        ((stk7 a uB2).readU64 (uB2.stackSp - 56 + 16), 0, 1), ((stk7 a uB2).readU64 (uB2.stackSp - 56 + 24), 1, 0),
        ((stk7 a uB2).readU64 (uB2.stackSp - 56 + 32), 0, 0), ((stk7 a uB2).readU64 (uB2.stackSp - 56 + 40), 1, 0),
        ((stk7 a uB2).readU64 (uB2.stackSp - 56 + 48), 0, 0)] ++
        ((List.range' 11 nm.toNat).map (accPtr ACC_MEM_LO (txAccSpecs c metas sg))).map (fun v => (v, 0, 0)))
      ([(stk7 a uB2).readU64 (uB2.stackSp - 56 + 0), (stk7 a uB2).readU64 (uB2.stackSp - 56 + 8),
        (stk7 a uB2).readU64 (uB2.stackSp - 56 + 16), (stk7 a uB2).readU64 (uB2.stackSp - 56 + 24),
        (stk7 a uB2).readU64 (uB2.stackSp - 56 + 32), (stk7 a uB2).readU64 (uB2.stackSp - 56 + 40),
        (stk7 a uB2).readU64 (uB2.stackSp - 56 + 48)] ++ (List.range' 11 nm.toNat).map (accPtr ACC_MEM_LO
          (txAccSpecs c metas sg))) := hWire0
  rw [t0, t1, t2, t3, t4, t5, t6, epr, ← hEnt, ← hVw] at hWire1
  have hPrivEq := hWire1.privileges.trans hP
  have hNeK (i j : Nat) (hi3 : 3 ≤ i) (hi : i < 11 + nm.toNat) (hj3 : 3 ≤ j) (hj : j < 11 + nm.toNat)
      (hne : i ≠ j) : metaKeyOrZero metas i ≠ metaKeyOrZero metas j := by
    rw [keyOr (by omega : i < metas.length), keyOr (by omega : j < metas.length)]
    exact txAccSpecs_nonDup_key_ne c metas sg (by omega) (by omega) hne (hNdJ i hi3 hi) (hNdJ j hj3 hj)
  have hIdxNd : ([4, 5, 6, 3, 7, 8, 9] ++ List.range' 11 nm.toNat).Nodup := by
    rw [List.nodup_append]
    refine ⟨by decide, List.nodup_range' .., fun x hx y hy => ?_⟩
    have range := List.mem_range'_1.mp hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  have hIdxB : ∀ i ∈ [4, 5, 6, 3, 7, 8, 9] ++ List.range' 11 nm.toNat, 3 ≤ i ∧ i < 11 + nm.toNat := by
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
    · have range := List.mem_range'_1.mp h
      omega
  have hKeys : (acs.map (·.key)).Nodup := by
    have hE : acs.map (·.key) =
        ([4, 5, 6, 3, 7, 8, 9] ++ List.range' 11 nm.toNat).map (metaKeyOrZero metas) := by
      simp [acs, tr, trailAcs, acs7, List.map_map, Function.comp_def]
    rw [hE]
    exact List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun hx hy hne =>
      hNeK _ _ (hIdxB _ hx).1 (hIdxB _ hx).2 (hIdxB _ hy).1 (hIdxB _ hy).2 hne) hIdxNd)
  have hProg := hAgJ 10 (by decide) (by omega)
  refine list_collateral_withdraw_trail hTr hv (lensKept_of_mid bounds hLen3 hNd3 hKeepS) ?_ ?_ hKeys ?_
    (by
      have g10 := geo bounds (by omega : 10 < metas.length) (hNdAll 10 (by decide))
      exact ⟨by omega, by omega⟩) ?_ hHiS hWire1 (hWire1.handler.trans hH) hULk (hScr.txAlloc.trans hTx2) hOp hSys
    (absRel_mid bounds hLen3 hNd3 hKeepS hW0 hW1 hR hOwn0 hOwn1 hNeCore hNeSpl) hNe22
    (lift_single_vault_spl hR hV)
  · intro x hx
    obtain ⟨j, hj3, hj, hView, hKeyE⟩ := hIdx x hx
    exact ⟨j, by omega, hNdJ j hj3 hj, hView, hKeyE.trans (keyOr (by omega))⟩
  · intro x hx
    obtain ⟨j, hj3, hj, hView, hKeyE⟩ := hIdx x hx
    rw [hView, hKeyE, keyOr (by omega : j < metas.length)]
    exact hAgJ j hj3 hj
  · intro x hx pI hWr
    obtain ⟨j, hj3, hj, hView, hKeyE⟩ := hIdx x hx
    rw [hView] at hWr
    rw [hKeyE, keyOr (by omega : j < metas.length)]
    exact metaIsWritable_of_cpiMetaAllowsWrite bounds (by omega) (hNdJ j hj3 hj) hPrivEq hWr
  · exact hProg.keyEq.trans ((keyOr (by omega : 10 < metas.length)).symm.trans hCore10)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdrawPayTrail."
end Percolator.Verify.AbstractVaultLinkedWithdrawPayTrail
