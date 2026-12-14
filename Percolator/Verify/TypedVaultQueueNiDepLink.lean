import Percolator.Verify.TypedVaultQueueNiDepCore
import LeanSVM.Verify.Hygiene

/-! # Generic Linked-Core Deposit Callback Discharge for `VaultDepositCommitSpec` -/

namespace Percolator.Verify.TypedVaultQueueNiDepLink

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator PercolatorVault Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedVaultDepositNoDilution Percolator.Verify.TypedVaultDepositNavPost
open Percolator.Verify.TypedVaultQueueNiDepCommitGeom Percolator.Verify.TypedVaultQueueNiDepHdrGeom
open Percolator.Verify.TypedVaultQueueNiDepCore

private theorem resolveKey_pfl {s : SvmState} {p : Ptr}
    {dex pfl dep tok mint dv tp : AccountView}
    (hNe : accKey s dex ≠ accKey s pfl) :
    resolveKey (cpiInfoKey s.mem)
      (expectedCpiInfosList s p [dex, pfl, dep, tok, mint, dv, tp]) (accKey s pfl) =
    some (expectedCpiInfo s (p + 56) pfl) := by
  unfold resolveKey expectedCpiInfosList
  rw [List.find?_cons_of_neg (by
    intro h
    exact hNe (of_decide_eq_true h))]
  exact List.find?_cons_of_pos (decide_eq_true rfl)

theorem deposit_linked_callback {sPost table u : SvmState}
    {perc dex pfl dep tok mint dv tp : AccountView} {amount : UInt64}
    (hRoom : MathSpecs.StackRoom sPost 1264)
    (hFrame : SymExec.SymFrame (fun _ => False) sPost table)
    (hStep : MathSpecs.StackStep sPost table 56)
    (hTail : SplTransport.TailMeta sPost table)
    (hCfg1 : CpiStaging.CfgKept sPost table) (hCfg2 : CpiStaging.CfgKept table u)
    (hCpi : sPost.cpiHandler =
      calleeLinkedProgramCpiHandler (accKey sPost perc) Core.dispatch defaultCpiHandler)
    (hLinked : sPost.linkedCalleeProgs = [pubkeyToBytes (accKey sPost perc)])
    (hWins : ∀ a ∈ [dex, pfl, dep, tok, mint, dv, tp], AccWindow a)
    (hMems : ∀ a ∈ [dex, pfl, dep, tok, mint, dv, tp], inAccMem a 88)
    (hPercMem : inAccMem perc 88)
    (hLens : ∀ a ∈ [dex, pfl, dep, tok, mint, dv, tp],
      a.dataPtr.toNat + (sPost.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      sPost.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (hDisj : ([dex, pfl, dep, tok, mint, dv, tp]).Pairwise fun a b =>
      a.toNat + 88 + (sPost.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
      b.toNat + 88 + (sPost.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat)
    (hNodup : ([dex, pfl, dep, tok, mint, dv, tp].map (accKey sPost)).Nodup)
    (hDexLen : sPost.readU64 (dex + ABI.accDataLenOffset) = Dex.size)
    (hPflLen : sPost.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (hTokLen : sPost.readU64 (tok + ABI.accDataLenOffset) = 165)
    (hMintLen : sPost.readU64 (mint + ABI.accDataLenOffset) = 82)
    (hDvLen : sPost.readU64 (dv + ABI.accDataLenOffset) = 165)
    (hPflOwn : accOwner sPost pfl = accKey sPost perc)
    (hTpId : accKey sPost tp = splTokenProgId)
    (hBytes : memReadBytes u.mem ((depositLayout (table.stackSp - 1208)
      dex pfl dep tok mint dv tp).call.inv u).dataPtr 9 =
      [IxOp.depositCollateral] ++ u64ToLeBytes amount)
    (wire : CpiInvokeSpec table u (depositLayout (table.stackSp - 1208)
      dex pfl dep tok mint dv tp).call perc ⟨table.stackSp - 1208 + 1120, 9⟩
      (depositLayout (table.stackSp - 1208) dex pfl dep tok mint dv tp).entries
      (depositLayout (table.stackSp - 1208) dex pfl dep tok mint dv tp).views)
    (hPriv : cpiPrivilegesValid u.mem ((depositLayout (table.stackSp - 1208)
      dex pfl dep tok mint dv tp).call.inv u) = true) :
    Nonempty (LinkedCoreDepositInputs table u
        (depositLayout (table.stackSp - 1208) dex pfl dep tok mint dv tp) perc pfl amount) ∧
      Nonempty (PortfolioCommitGeometry u.mem
        ((depositLayout (table.stackSp - 1208) dex pfl dep tok mint dv tp).call.inv u) pfl) ∧
      PortfolioHeaderGeometry u.mem
        ((depositLayout (table.stackSp - 1208) dex pfl dep tok mint dv tp).call.inv u) pfl
        (accKey table perc) := by
  have hHi : table.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hStep.2 hRoom.2
  have hMemEq (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : table.mem x = sPost.mem x :=
    hFrame.mem x (fun h => h.elim (fun hSp => by
      have := hRoom.2
      omega) False.elim)
  have hKeyEq (a : AccountView) (ha : inAccMem a 88) : accKey table a = accKey sPost a :=
    readPubkey_eq_of_memEqRange (by have h8 : a.keyPtr.toNat = a.toNat + 8 :=
                                      u64_add_toNat_noWrap (by have := ha.2
                                                               change a.toNat + 8 < 2 ^ 64
                                                               omega)
                                    have := ha.2
                                    omega)
      (fun x hx => hMemEq x (by unfold inSpan at hx
                                have h8 : a.keyPtr.toNat = a.toNat + 8 :=
                                  u64_add_toNat_noWrap (by have := ha.2
                                                           change a.toNat + 8 < 2 ^ 64
                                                           omega)
                                have := ha.1
                                omega))
  have hOwnEq (a : AccountView) (ha : inAccMem a 88) : accOwner table a = accOwner sPost a :=
    readPubkey_eq_of_memEqRange (by have h40 : a.ownerPtr.toNat = a.toNat + 40 :=
                                      u64_add_toNat_noWrap (by have := ha.2
                                                               change a.toNat + 40 < 2 ^ 64
                                                               omega)
                                    have := ha.2
                                    omega)
      (fun x hx => hMemEq x (by unfold inSpan at hx
                                have h40 : a.ownerPtr.toNat = a.toNat + 40 :=
                                  u64_add_toNat_noWrap (by have := ha.2
                                                           change a.toNat + 40 < 2 ^ 64
                                                           omega)
                                have := ha.1
                                omega))
  have hLenEq (a : AccountView) (ha : inAccMem a 88) :
      table.readU64 (a + ABI.accDataLenOffset) = sPost.readU64 (a + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by have h80 : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 :=
                                   u64_add_toNat_noWrap (by have := ha.2
                                                            change a.toNat + 80 < 2 ^ 64
                                                            omega)
                                 have := ha.2
                                 omega)
      (fun x hx => hMemEq x (by unfold inSpan at hx
                                have h80 : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 :=
                                  u64_add_toNat_noWrap (by have := ha.2
                                                           change a.toNat + 80 < 2 ^ 64
                                                           omega)
                                have := ha.1
                                omega))
  have hLensT : ∀ a ∈ [dex, pfl, dep, tok, mint, dv, tp],
      a.dataPtr.toNat + (table.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      table.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := fun a ha => by
    rw [hLenEq a (hMems a ha)]
    exact hLens a ha
  have hDisjT : ([dex, pfl, dep, tok, mint, dv, tp]).Pairwise fun a b =>
      a.toNat + 88 + (table.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
      b.toNat + 88 + (table.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat := by
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb h => ?_) hDisj
    rw [hLenEq a (hMems a ha), hLenEq b (hMems b hb)]
    exact h
  have hNodupT : ([dex, pfl, dep, tok, mint, dv, tp].map (accKey table)).Nodup := by
    have hMap : [dex, pfl, dep, tok, mint, dv, tp].map (accKey table) =
        [dex, pfl, dep, tok, mint, dv, tp].map (accKey sPost) :=
      List.map_congr_left (fun a ha => hKeyEq a (hMems a ha))
    rw [hMap]
    exact hNodup
  have hDexT := (hLenEq dex (hMems dex (by simp))).trans hDexLen
  have hPflT := (hLenEq pfl (hMems pfl (by simp))).trans hPflLen
  have hTokT := (hLenEq tok (hMems tok (by simp))).trans hTokLen
  have hMintT := (hLenEq mint (hMems mint (by simp))).trans hMintLen
  have hDvT := (hLenEq dv (hMems dv (by simp))).trans hDvLen
  have hPflOwnT : accOwner table pfl = accKey table perc :=
    (hOwnEq pfl (hMems pfl (by simp))).trans (hPflOwn.trans (hKeyEq perc hPercMem).symm)
  have hTpIdT : accKey table tp = splTokenProgId :=
    (hKeyEq tp (hMems tp (by simp))).trans hTpId
  obtain ⟨G⟩ := deposit_portfolio_commit_geom hHi hWins hMems hLensT hDisjT hNodupT hPercMem
    hPflT hPflOwnT wire rfl hPriv
  have hHdr := deposit_portfolio_header_geom hHi hWins hMems hLensT hDisjT hNodupT
    hDexT hPflT hTokT hDvT wire rfl hPriv
  have hProgKeyU : memReadPubkey u.mem
      ((depositLayout (table.stackSp - 1208) dex pfl dep tok mint dv tp).call.inv u).progKeyPtr =
      accKey table perc := by
    rw [wire.programPtr]
    have h8 : perc.keyPtr.toNat = perc.toNat + 8 :=
      u64_add_toNat_noWrap (by have := hPercMem.2
                               change perc.toNat + 8 < 2 ^ 64
                               omega)
    exact readPubkey_eq_of_memEqRange (by have := hPercMem.2
                                          omega)
      (fun x hx => wire.above x (by unfold inSpan at hx
                                    have := hPercMem.1
                                    omega))
  have hNe01 : accKey table dex ≠ accKey table pfl := by
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hNodupT
    exact hNodupT.1.1
  have hPflMem := hMems pfl (by simp)
  have hPflCap : inAccMem (pfl.dataPtr + PflOff.capital) 8 := by
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    have hCap : PflOff.capital.toNat = 88 := rfl
    have hS : PflOff.size.toNat = 976 := rfl
    have hDP : pfl.dataPtr.toNat = pfl.toNat + 88 :=
      u64_add_toNat_noWrap (by have := hPflMem.2
                               omega)
    have hBnd := (hLensT pfl (by simp)).1
    rw [hPflT] at hBnd
    have hA : (pfl.dataPtr + PflOff.capital).toNat = pfl.toNat + 176 := by
      rw [u64_add_toNat_noWrap (by omega), hDP, hCap]
    exact ⟨by have := hPflMem.1
              omega, by omega⟩
  exact ⟨⟨{
    handler := by rw [wire.handler, hTail.1, hCpi, hKeyEq perc hPercMem]
    program := (isProgInv_iff_readPubkey (accKey table perc) u _).mpr hProgKeyU
    window := hWins pfl (by simp)
    windows := hWins
    index := 1
    w := 1
    sg := 0
    infoPtr := (depositLayout (table.stackSp - 1208) dex pfl dep tok mint dv tp).call.infosPtr + 56
    idx := rfl
    found := resolveKey_pfl hNe01
    wnz := by decide
    committed := by
      unfold cpiModeOf
      rw [hCfg2.2.2, hCfg1.2.2, hLinked, memReadBytes_32_eq_pubkeyToBytes_mem, hProgKeyU,
        hKeyEq perc hPercMem]
      simp
    lenMax := by rw [hPflT]
                 decide
    fit := by rw [hPflT]
              decide
    capitalMem := hPflCap
    geometry := G.toCollateralCommitGeometry
    inputs := fun cs hM => deposit_core_inputs hHi hWins hNodupT hDexT hPflT hTokT hMintT hDvT
      hTpIdT wire rfl hPriv hBytes hM
  }⟩, ⟨G⟩, hHdr⟩

end Percolator.Verify.TypedVaultQueueNiDepLink

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiDepLink."
