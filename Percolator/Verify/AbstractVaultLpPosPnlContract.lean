import Percolator.Verify.AbstractVaultLpPosPnlBridge
import LeanSVM.Verify.ChainLiveness
import LeanSVM.Verify.Hygiene
/-!
Symbolic `CoreVaultWithdrawPaymentContract` for the positive-PnL flat-leg withdrawal witness
(`AbstractVaultLpPosPnlWitness`, Issue #150).
-/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultLpPosPnlContract
open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.CpiCommitAuto LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.MathSpecs Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal Percolator.Verify.AbstractVaultLpWithdrawPre
open Percolator.Verify.AbstractVaultLpWitnessFixture Percolator.Verify.AbstractVaultLpFlatWdBridge
open Percolator.Verify.AbstractVaultLpFlatCpiBridge Percolator.Verify.AbstractVaultLpPosPnlFixture
open Percolator.Verify.AbstractVaultLpPosPnlCore Percolator.Verify.AbstractVaultLpPosPnlBridge
theorem wdrPosPv_bounds : AgaveTxBounds sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners wdrPosPvIx :=
  ⟨by decide, fun m _ => sampleDbPosPnl_stride_bound m.key, by decide +kernel⟩
private theorem wdrPos_slot_data (outerIdx : Nat) (hO : outerIdx < 11) :
    let specs := txAccSpecs sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners
    let slot := accPtr ACC_MEM_LO specs outerIdx
    let data := (sampleDbPosPnl.acctOrEmpty (wdrPosPvMetas[outerIdx]'hO).key).data
    (wdrPosPre0.readU64 (slot + ABI.accDataLenOffset)).toNat = data.size ∧
    ∀ k < data.size, wdrPosPre0.mem (AccountView.dataPtr slot + UInt64.ofNat k) = byteArrayRead data k := by
  have hO' : outerIdx < (txAccSpecs sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners).length := by
    rw [txAccSpecs_length]
    exact hO
  have hNdO : ((txAccSpecs sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners)[outerIdx]'hO').isDup = false := by
    have hAll : (txAccSpecs sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners).all (fun s => !s.isDup) = true := by
      decide +kernel
    simpa using List.all_eq_true.mp hAll _ (List.getElem_mem hO')
  have hLenAll : ∀ j : Fin 11,
      (wdrPosPre0.readU64 (accPtr ACC_MEM_LO (txAccSpecs sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners) j.val +
        ABI.accDataLenOffset)).toNat =
      (sampleDbPosPnl.acctOrEmpty (wdrPosPvMetas[j.val]'j.isLt).key).data.size := by decide +kernel
  exact ⟨hLenAll ⟨outerIdx, hO⟩, fun k hk =>
    serializeTx_slot_readU8 sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners wdrPosPvIx
      sampleVaultLpConfig.vaultProgId wdrPosPv_bounds hO hNdO k hk⟩

private theorem memReadBytes_getElem? (m : UInt64 → UInt8) :
    ∀ (n k : Nat) (p : Ptr), k < n → (memReadBytes m p n)[k]? = some (m (p + UInt64.ofNat k))
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ + 1, 0, p, _ => by simp [memReadBytes]
  | n + 1, k + 1, p, hk => by
    have hAdd : p + 1 + UInt64.ofNat k = p + UInt64.ofNat (k + 1) := by
      simp only [u64_add_assoc, UInt64.ofNat_add, UInt64.add_comm (1 : UInt64)]
      rfl
    simpa only [memReadBytes, List.getElem?_cons_succ, hAdd] using
      memReadBytes_getElem? m n k (p + 1) (Nat.lt_of_succ_lt_succ hk)
private def wdrPosOuter : Fin 7 → Fin 11
  | ⟨0, _⟩ => ⟨4, by decide⟩ | ⟨1, _⟩ => ⟨5, by decide⟩ | ⟨2, _⟩ => ⟨6, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩ | ⟨4, _⟩ => ⟨7, by decide⟩ | ⟨5, _⟩ => ⟨8, by decide⟩
  | ⟨6, _⟩ => ⟨9, by decide⟩
private theorem wdrPos_concrete_facts :
    (∀ j : Fin 7,
      accPtr ACC_MEM_LO (txAccSpecs sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners) (wdrPosOuter j).val =
        (Seven sampleWdrAccs)[j.val]'j.isLt ∧
      (wdrPosPvMetas[(wdrPosOuter j).val]'(wdrPosOuter j).isLt).key = (wdrPosCoreMetas[j.val]'j.isLt).key ∧
      (wdrPosPre0.readU64 (((Seven sampleWdrAccs)[j.val]'j.isLt) + ABI.accDataLenOffset)).toNat +
        ABI.accStrideRoundAdd.toNat < 2 ^ 64 ∧
      wdrPosFlatPre.readU64 (wdrPosSlot j.val + ABI.accLamportsOffset) =
        wdrPosPre0.readU64 (((Seven sampleWdrAccs)[j.val]'j.isLt) + ABI.accLamportsOffset) ∧
      wdrPosFlatPre.readU64 (wdrPosSlot j.val + ABI.accDataLenOffset) =
        wdrPosPre0.readU64 (((Seven sampleWdrAccs)[j.val]'j.isLt) + ABI.accDataLenOffset) ∧
      ∀ k : Fin 32, wdrPosFlatPre.mem (wdrPosSlot j.val + ABI.accOwnerOffset + UInt64.ofNat k.val) =
        wdrPosPre0.mem (((Seven sampleWdrAccs)[j.val]'j.isLt) + ABI.accOwnerOffset + UInt64.ofNat k.val)) ∧
    ACC_MEM_LO.toNat + 8 + totalAccsBytes wdrPosSpecs + 8 + (9 : UInt64).toNat + 32 < 2 ^ 64 ∧
    (∀ j : Fin 9, ([IxOp.withdrawCollateral] ++ u64ToLeBytes 200000)[j.val]? =
      some (byteArrayRead wdrPosCoreIx j.val)) ∧
    memReadPubkey wdrPosPre0.mem (sampleWdrAccs.percProg + ABI.accKeyOffset) =
      sampleVaultLpConfig.w.progId ∧
    (∀ a b : Fin 7, a.val ≠ b.val →
      ((Seven sampleWdrAccs)[a.val]'a.isLt).toNat + 88 +
        (wdrPosPre0.readU64 ((Seven sampleWdrAccs)[a.val]'a.isLt + ABI.accDataLenOffset)).toNat ≤
        ((Seven sampleWdrAccs)[b.val]'b.isLt).toNat ∨
      ((Seven sampleWdrAccs)[b.val]'b.isLt).toNat + 88 +
        (wdrPosPre0.readU64 ((Seven sampleWdrAccs)[b.val]'b.isLt + ABI.accDataLenOffset)).toNat ≤
        ((Seven sampleWdrAccs)[a.val]'a.isLt).toNat) ∧
    wdrPosPre0.readU64 (AccountView.dataPtr sampleWdrAccs.destTok + SPL_TOKEN_AMOUNT_OFF) =
      wdrPosFlatPre.readU64 (AccountView.dataPtr (wdrPosSlot 3) + SPL_TOKEN_AMOUNT_OFF) ∧
    wdrPosPre0.readU64 (AccountView.dataPtr sampleWdrAccs.dexVault + SPL_TOKEN_AMOUNT_OFF) =
      wdrPosFlatPre.readU64 (AccountView.dataPtr (wdrPosSlot 5) + SPL_TOKEN_AMOUNT_OFF) ∧
    (wdrPosFlatPre.readU64 (AccountView.dataPtr (wdrPosSlot 3) + SPL_TOKEN_AMOUNT_OFF)).toNat +
      (200000 : UInt64).toNat < 2 ^ 64 ∧
    (200000 : UInt64).toNat ≤
      (wdrPosFlatPre.readU64 (AccountView.dataPtr (wdrPosSlot 5) + SPL_TOKEN_AMOUNT_OFF)).toNat := by
  decide +kernel

private theorem wdrPos_geom_mems :
    (∀ a ∈ Seven sampleWdrAccs, inAccMem a 88) ∧
    (∀ a ∈ Seven sampleWdrAccs, a.dataPtr.toNat + (wdrPosPre0.readU64 (a + ABI.accDataLenOffset)).toNat < 2 ^ 64) := by
  simp only [Seven, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
  decide +kernel
/-- Symbolic `CoreVaultWithdrawPaymentContract` for `sampleDbPosPnl` (amount `200000`). -/
theorem wdrPos_payment_contract {P : SvmState}
    (hMem : ∀ x, sampleWdrAccs.destTok.toNat ≤ x.toNat → P.mem x = wdrPosPre0.mem x)
    (hSpLo : 1208 ≤ P.stackSp.toNat) (hSpHi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTxA : P.txDataAllocated = 0)
    (hCpi : P.cpiHandler = calleeLinkedProgramCpiHandler sampleVaultLpConfig.w.progId Core.dispatch
      defaultCpiHandler) :
    CoreVaultWithdrawPaymentContract P sampleWdrAccs.percProg sampleWdrAccs.dex sampleWdrAccs.vaultPfl
      sampleWdrAccs.vaultAuthPda sampleWdrAccs.destTok sampleWdrAccs.mint sampleWdrAccs.dexVault
      sampleWdrAccs.tokProg 200000 := by
  intro u hTxU wire hData hPriv
  let inv := (wdrPosVL P).call.inv u
  obtain ⟨hUMem, hInfoEq, hNd, hRes, hSpecs, hMW⟩ := wdrPos_resolve_specs hMem hSpHi wire hPriv
  obtain ⟨hF7, hTotB, hIxEq, hProgB, hDisj7, hDestF, hVaultF, hDestNW, hVaultGe⟩ := wdrPos_concrete_facts
  have hLenI : inv.infos.length = 7 := hInfoEq ▸ rfl
  have hIxLen : inv.dataLen = 9 := wire.dataLen
  have hTxInv : inv.txDataAllocated = 0 := hTxU.trans hTxA
  have hInfoAt : ∀ j (hj : j < 7),
      (inv.infos[j]'(hLenI ▸ hj)).dataPtr = ((Seven sampleWdrAccs)[j]'hj).dataPtr ∧
      (inv.infos[j]'(hLenI ▸ hj)).dataLen =
        wdrPosPre0.readU64 (((Seven sampleWdrAccs)[j]'hj) + ABI.accDataLenOffset) ∧
      (inv.infos[j]'(hLenI ▸ hj)).lamportsPtr = ((Seven sampleWdrAccs)[j]'hj) + ABI.accLamportsOffset ∧
      (inv.infos[j]'(hLenI ▸ hj)).ownerPtr = ((Seven sampleWdrAccs)[j]'hj) + ABI.accOwnerOffset := fun j hj => by
    have hCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    simp only [inv, hInfoEq]
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨rfl, rfl, rfl, rfl⟩
  have hBounds : cpiCalleeMarshalBoundsBool u.mem inv = true := by
    unfold cpiCalleeMarshalBoundsBool
    rw [hRes, hSpecs, hIxLen]
    have hAll : inv.infos.all (fun info => decide (info.dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) =
        true := List.all_eq_true.mpr fun info hMemI => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hMemI
      have hj7 : j < 7 := hLenI ▸ hj
      rw [(hInfoAt j hj7).2.1]
      exact decide_eq_true (hF7 ⟨j, hj7⟩).2.2.1
    change (decide (inv.infos.length ≤ 255) &&
      inv.infos.all (fun info => decide (info.dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) &&
      decide (ACC_MEM_LO.toNat + 8 + totalAccsBytes wdrPosSpecs + 8 + (9 : UInt64).toNat + 32 < 2 ^ 64)) = true
    rw [hLenI, hAll, decide_eq_true hTotB]
    rfl
  have hAccs : ∀ i (hi : i < inv.infos.length),
      let info := inv.infos[i]'hi
      let data := (wdrPosCoreDb.acctOrEmpty (wdrPosCoreMetas[i]'(hLenI ▸ hi)).key).data
      info.dataLen.toNat = data.size ∧
      ∀ k < data.size, u.mem (info.dataPtr + UInt64.ofNat k) = byteArrayRead data k := by
    intro i hi
    have hi7 : i < 7 := hLenI ▸ hi
    obtain ⟨hDpI, hDlI, _, _⟩ := hInfoAt i hi7
    obtain ⟨hPtr, hKeyEq, _⟩ := hF7 ⟨i, hi7⟩
    obtain ⟨hLen, hBytes⟩ := wdrPos_slot_data (wdrPosOuter ⟨i, hi7⟩).val (wdrPosOuter ⟨i, hi7⟩).isLt
    rw [hPtr, hKeyEq] at hLen hBytes
    let v := (Seven sampleWdrAccs)[i]'hi7
    obtain ⟨hGe, hNW, _⟩ := wdrPos_seven_ge v (List.mem_cons_of_mem _ (List.getElem_mem hi7))
    have h88 : (ABI.accDataOffset : UInt64).toNat = 88 := rfl
    have hDp : v.dataPtr.toNat = v.toNat + 88 := u64_add_toNat_noWrap (by omega)
    have hSize : (wdrPosCoreDb.acctOrEmpty (wdrPosCoreMetas[i]'hi7).key).data.size =
        (wdrPosPre0.readU64 (v + ABI.accDataLenOffset)).toNat := hLen.symm
    refine ⟨hDlI ▸ hLen, fun k hk => ?_⟩
    have hMod : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
    have hGeK : sampleWdrAccs.destTok.toNat ≤ (v.dataPtr + UInt64.ofNat k).toNat := by
      rw [u64_add_toNat_noWrap (by omega), hDp, hMod]
      omega
    rw [hDpI]
    exact (hUMem _ hGeK).trans (hBytes k hk)
  have hIxBytes : ∀ k < wdrPosCoreIx.size, u.mem (inv.dataPtr + UInt64.ofNat k) = byteArrayRead wdrPosCoreIx k := by
    intro k hk
    have hk9 : k < 9 := hk
    have h1 := memReadBytes_getElem? u.mem 9 k inv.dataPtr hk9
    have h2 : (memReadBytes u.mem inv.dataPtr 9)[k]? = some (byteArrayRead wdrPosCoreIx k) := by
      rw [show memReadBytes u.mem inv.dataPtr 9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes 200000 from hData]
      exact hIxEq ⟨k, hk9⟩
    exact Option.some.inj (h1.symm.trans h2)
  have hMarshal : marshalCpiCalleeState sampleVaultLpConfig.w.progId u.mem inv = some wdrPosFlatPre :=
    marshalCpiCalleeState_eq_flat hBounds hRes hSpecs hLenI hAccs (hIxLen ▸ rfl) hIxBytes hTxInv
      rfl rfl rfl rfl rfl rfl
  obtain ⟨flatPost, hCoreRun, hDiff, hHdrEq, hCap, hLock, hIm, hDBal, hVBal⟩ := wdrPosFlat_core_ok
  have hProgEq : isProgInv sampleVaultLpConfig.w.progId u.mem inv := by
    have hPk : memReadPubkey u.mem inv.progKeyPtr = sampleVaultLpConfig.w.progId := by
      rw [wire.programPtr]
      change memReadPubkey u.mem (sampleWdrAccs.percProg + ABI.accKeyOffset) = _
      obtain ⟨hGe, hNW, _⟩ := wdrPos_seven_ge sampleWdrAccs.percProg (List.mem_cons_self ..)
      have h8 : (ABI.accKeyOffset : UInt64).toNat = 8 := rfl
      have hAdd : (sampleWdrAccs.percProg + ABI.accKeyOffset).toNat = sampleWdrAccs.percProg.toNat + 8 :=
        u64_add_toNat_noWrap (by omega)
      exact (memReadPubkey_eq_of_ge hUMem (by omega) (by omega)).trans hProgB
    exact ⟨congrArg Pubkey.w0 hPk, congrArg Pubkey.w1 hPk, congrArg Pubkey.w2 hPk, congrArg Pubkey.w3 hPk⟩
  have hHand : P.cpiHandler u.mem inv = (0, commitCpiCalleeWritable u.mem inv flatPost) := by
    rw [hCpi]
    exact calleeLinkedCpiHandler_callee_succeeds sampleVaultLpConfig.w.progId
      (calleeEntryOfProgram Core.dispatch) defaultCpiHandler u.mem inv wdrPosFlatPre flatPost
      hProgEq hPriv hMarshal
      ((calleeEntryOfProgram_ok0_iff Core.dispatch wdrPosFlatPre flatPost).mpr hCoreRun) hDiff
  have hp0 : (P.stackSp - 1208 + 280).toNat + 56 * (Seven sampleWdrAccs).length ≤ STACK_MEM_HI.toNat := by
    have hSub : (P.stackSp - 1208).toNat = P.stackSp.toNat - 1208 := u64_sub_toNat_noWrap (by
      have : (1208 : UInt64).toNat = 1208 := rfl
      omega)
    have hLim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have hAdd : (P.stackSp - 1208 + 280).toNat = (P.stackSp - 1208).toNat + 280 := u64_add_toNat_noWrap (by
      have : (280 : UInt64).toNat = 280 := rfl
      omega)
    change _ + 56 * 7 ≤ _
    omega
  have hGeom : CpiSlotsGeom inv.infos (Seven sampleWdrAccs) := by
    rw [hInfoEq]
    exact CpiSlotsGeom.of_expected hp0 wdrPos_geom_mems.1 wdrPos_geom_mems.2
      fun j1 j2 h1 h2 hne => hDisj7 ⟨j1, h1⟩ ⟨j2, h2⟩ hne
  have hOrigLen : ∀ i (hi : i < inv.infos.length),
      (inv.infos[i]'hi).dataLen = memReadU64 u.mem ((inv.infos[i]'hi).lamportsPtr + 8) ∧
      (inv.infos[i]'hi).dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
    intro i hi
    have hi7 : i < 7 := hLenI ▸ hi
    obtain ⟨_, hDlI, hLpI, _⟩ := hInfoAt i hi7
    obtain ⟨hGe, hNW, hMax⟩ := wdrPos_seven_ge ((Seven sampleWdrAccs)[i]'hi7)
      (List.mem_cons_of_mem _ (List.getElem_mem hi7))
    have hEqOff : ((Seven sampleWdrAccs)[i]'hi7) + ABI.accLamportsOffset + 8 =
        ((Seven sampleWdrAccs)[i]'hi7) + ABI.accDataLenOffset := by
      simp [ABI.accLamportsOffset, ABI.accDataLenOffset, u64_add_assoc]
    have h80 : (ABI.accDataLenOffset : UInt64).toNat = 80 := rfl
    have hAdd : (((Seven sampleWdrAccs)[i]'hi7) + ABI.accDataLenOffset).toNat =
        ((Seven sampleWdrAccs)[i]'hi7).toNat + 80 := u64_add_toNat_noWrap (by omega)
    rw [hDlI, hLpI, hEqOff]
    exact ⟨(memReadU64_eq_of_ge hUMem (by omega) (by omega)).symm, hMax⟩
  have hUnch : ∀ i (hi : i < inv.infos.length), cpiMetaAllowsWrite u.mem inv (inv.infos[i]'hi) = true →
      let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) i
      flatPost.readU64 (slot + ABI.accLamportsOffset) = memReadU64 u.mem (inv.infos[i]'hi).lamportsPtr ∧
      flatPost.readU64 (slot + ABI.accDataLenOffset) = (inv.infos[i]'hi).dataLen ∧
      ∀ k < 32, flatPost.mem (slot + ABI.accOwnerOffset + UInt64.ofNat k) =
        u.mem ((inv.infos[i]'hi).ownerPtr + UInt64.ofNat k) := by
    intro i hi _
    have hi7 : i < 7 := hLenI ▸ hi
    obtain ⟨hL, hD, hO⟩ := hHdrEq i hi7
    rw [hSpecs]
    obtain ⟨_, hVD, hVL, hVO⟩ := hInfoAt i hi7
    obtain ⟨_, _, _, hPL, hPD, hPO⟩ := hF7 ⟨i, hi7⟩
    obtain ⟨hGe, hNW, _⟩ := wdrPos_seven_ge ((Seven sampleWdrAccs)[i]'hi7)
      (List.mem_cons_of_mem _ (List.getElem_mem hi7))
    have h72 : (ABI.accLamportsOffset : UInt64).toNat = 72 := rfl
    have h40 : (ABI.accOwnerOffset : UInt64).toNat = 40 := rfl
    have hA72 : (((Seven sampleWdrAccs)[i]'hi7) + ABI.accLamportsOffset).toNat =
        ((Seven sampleWdrAccs)[i]'hi7).toNat + 72 := u64_add_toNat_noWrap (by omega)
    have hA40 : (((Seven sampleWdrAccs)[i]'hi7) + ABI.accOwnerOffset).toNat =
        ((Seven sampleWdrAccs)[i]'hi7).toNat + 40 := u64_add_toNat_noWrap (by omega)
    have hUL : memReadU64 u.mem (((Seven sampleWdrAccs)[i]'hi7) + ABI.accLamportsOffset) =
        wdrPosPre0.readU64 (((Seven sampleWdrAccs)[i]'hi7) + ABI.accLamportsOffset) :=
      memReadU64_eq_of_ge hUMem (by omega) (by omega)
    have hUO : ∀ k < 32, u.mem (((Seven sampleWdrAccs)[i]'hi7) + ABI.accOwnerOffset + UInt64.ofNat k) =
        wdrPosPre0.mem (((Seven sampleWdrAccs)[i]'hi7) + ABI.accOwnerOffset + UInt64.ofNat k) := fun k hk => hUMem _ (by
      have hMod : (UInt64.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
      rw [u64_add_toNat_noWrap (by omega), hA40, hMod]
      omega)
    exact ⟨by rw [hVL, hUL, hL, hPL], by rw [hVD, hD, hPD], fun k hk => by rw [hVO, hUO k hk, hO k hk, hPO ⟨k, hk⟩]⟩
  obtain ⟨hDataLens, hWbOk, hZeroInc⟩ := agave_commit_checks_ok hRes rfl hNd hGeom hOrigLen hUnch
  have hRB : ∀ (j : Nat) (hj : j < 7) (off : UInt64), wdrPosWritable j = true →
      off.toNat + 8 ≤ (wdrPosPre0.readU64 (((Seven sampleWdrAccs)[j]'hj) + ABI.accDataLenOffset)).toNat →
      memReadU64 (commitCpiCalleeWritable u.mem inv flatPost) (((Seven sampleWdrAccs)[j]'hj).dataPtr + off) =
      flatPost.readU64 (AccountView.dataPtr (wdrPosSlot j) + off) := fun j hj off hW hOff => by
    obtain ⟨hDpJ, hDlJ, _, _⟩ := hInfoAt j hj
    have h := commitCpiCalleeWritable_slot_data_u64 (cs' := flatPost) hRes hNd hGeom (i := j)
      (hLenI ▸ hj) ((hMW j hj).trans hW) (off := off) (hDlJ ▸ hOff)
    change memReadU64 (commitCpiCalleeWritable u.mem inv flatPost) ((inv.infos[j]'(hLenI ▸ hj)).dataPtr + off) =
      flatPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) j) + off) at h
    rw [hSpecs, hDpJ] at h
    exact h
  have hDestU : memReadU64 u.mem (AccountView.dataPtr sampleWdrAccs.destTok + SPL_TOKEN_AMOUNT_OFF) =
      wdrPosFlatPre.readU64 (AccountView.dataPtr (wdrPosSlot 3) + SPL_TOKEN_AMOUNT_OFF) :=
    (memReadU64_eq_of_ge hUMem (by decide) (by decide)).trans hDestF
  have hVaultU : memReadU64 u.mem (AccountView.dataPtr sampleWdrAccs.dexVault + SPL_TOKEN_AMOUNT_OFF) =
      wdrPosFlatPre.readU64 (AccountView.dataPtr (wdrPosSlot 5) + SPL_TOKEN_AMOUNT_OFF) :=
    (memReadU64_eq_of_ge hUMem (by decide) (by decide)).trans hVaultF
  refine ⟨commitCpiCalleeWritable u.mem inv flatPost, hDataLens, hHand, fun _ => hWbOk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hZeroInc, UInt64.add_zero]
    exact UInt64.le_refl _
  · rw [hZeroInc, UInt64.add_zero, hTxA]
    decide
  · have h3 := hRB 3 (by decide) SPL_TOKEN_AMOUNT_OFF rfl (by decide +kernel)
    exact h3.trans (hDBal.trans (congrArg (· + 200000) hDestU.symm))
  · have h5 := hRB 5 (by decide) SPL_TOKEN_AMOUNT_OFF rfl (by decide +kernel)
    exact h5.trans (hVBal.trans (congrArg (· - 200000) hVaultU.symm))
  · rw [hDestU]
    exact hDestNW
  · rw [hVaultU]
    exact hVaultGe
  · have h1i := hRB 1 (by decide) PflOff.totalIm rfl (by decide +kernel)
    have h1c := hRB 1 (by decide) PflOff.capital rfl (by decide +kernel)
    have h1l := hRB 1 (by decide) PflOff.totalLockedMm rfl (by decide +kernel)
    refine ⟨Or.inl (h1i.trans hIm), ?_⟩
    rw [show memReadU64 (commitCpiCalleeWritable u.mem inv flatPost)
        (sampleWdrAccs.vaultPfl.dataPtr + PflOff.capital) = 800000 from h1c.trans hCap,
      show memReadU64 (commitCpiCalleeWritable u.mem inv flatPost)
        (sampleWdrAccs.vaultPfl.dataPtr + PflOff.totalLockedMm) = 0 from h1l.trans hLock]
    decide

end Percolator.Verify.AbstractVaultLpPosPnlContract
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpPosPnlContract."
