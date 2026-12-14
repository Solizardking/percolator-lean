import Percolator.Verify.TypedInsDelayedExitDirectHelpers
import LeanSVM.Verify.Hygiene

/-!
# Proposal-Level Post-CPI Readback for Core WithdrawInsurance (Issue #148)

Lifts `core_withdraw_cs_post` through `calleeLinkedProgramCpiHandler_callee_ok` and
`commitCpiCalleeWritable_slot_readback` to exact `proposal call u` readback on `dex`, `mkt`,
and `vault` (headers, `totalInsurance`, `vaultBalance`, `mkt.insurance`, and unchanged bytes).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitDirectProp

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
  LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedInsCpiForward Percolator.Verify.TypedInsWithdrawExists
  Percolator.Verify.TypedInsWithdrawPayment Percolator.Verify.TypedCoreCpiDischarge
  Percolator.Verify.TypedInsDelayedExitDirectReadback
  Percolator.Verify.TypedInsDelayedExitDirectCpi
  Percolator.Verify.TypedInsDelayedExitDirectHelpers

/-- Proposal-level readback on `dex`, `mkt`, and `vault` after `Core.dispatch` Op 9 succeeds. -/
theorem direct_withdraw_proposal_post {P u t : SvmState}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView}
    {payout : UInt64} {fallback : VerifyCpiHandler}
    (spec : CpiForwardSpec P u t (WL P dex mkt pool destTok mint vault tokProg).call percProg
      ⟨P.stackSp - 736 + 544, 9⟩ (withdrawEntries dex mkt pool destTok mint vault tokProg)
      [dex, mkt, pool, destTok, mint, vault, tokProg] 736)
    (hBytes : memReadBytes u.mem ((WL P dex mkt pool destTok mint vault tokProg).call.inv u).dataPtr 9 =
      [IxOp.withdrawInsurance] ++ u64ToLeBytes payout)
    (hHi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hProgMem : inAccMem percProg 88)
    (hHand : P.cpiHandler = calleeLinkedProgramCpiHandler (accKey P percProg) Core.dispatch fallback)
    (hMems : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], inAccMem a 88)
    (hNodup : ([dex, mkt, pool, destTok, mint, vault, tokProg].map (accKey P)).Nodup)
    (hLens : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      a.dataPtr.toNat + (P.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      P.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (hSlotsDisj : [dex, mkt, pool, destTok, mint, vault, tokProg].Pairwise fun a b =>
      a.toNat + 88 + (P.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
      b.toNat + 88 + (P.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat)
    (hTokId : accKey P tokProg = splTokenProgId)
    (hDexLen : P.readU64 (dex + ABI.accDataLenOffset) = 136)
    (hMktLen : P.readU64 (mkt + ABI.accDataLenOffset) = 464)
    (hDestLen : P.readU64 (destTok + ABI.accDataLenOffset) = 165)
    (hMintLen : P.readU64 (mint + ABI.accDataLenOffset) = 82)
    (hVaultLen : P.readU64 (vault + ABI.accDataLenOffset) = 165)
    (hVaultDel0 : P.readU32 (AccountView.dataPtr vault + 72) = 0)
    (hVaultNN : P.readU32 (AccountView.dataPtr vault + 109) = 0) :
    let prop := proposal (WL P dex mkt pool destTok mint vault tokProg).call u
    (memReadU64 prop (dex + ABI.accLamportsOffset) = memReadU64 u.mem (dex + ABI.accLamportsOffset) ∧
      memReadU64 prop (dex + ABI.accDataLenOffset) = memReadU64 u.mem (dex + ABI.accDataLenOffset) ∧
      (∀ j < 32, prop (AccountView.ownerPtr dex + UInt64.ofNat j) =
        u.mem (AccountView.ownerPtr dex + UInt64.ofNat j)) ∧
      memReadU64 prop (AccountView.dataPtr dex + DexOff.totalInsurance) =
        P.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) - payout ∧
      memReadU64 prop (AccountView.dataPtr dex + DexOff.vaultBalance) =
        P.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - payout ∧
      (∀ off < 136, ¬ (DexOff.totalInsurance.toNat ≤ off ∧ off < DexOff.totalInsurance.toNat + 8) →
        ¬ (DexOff.vaultBalance.toNat ≤ off ∧ off < DexOff.vaultBalance.toNat + 8) →
        prop (AccountView.dataPtr dex + UInt64.ofNat off) =
          P.mem (AccountView.dataPtr dex + UInt64.ofNat off))) ∧
    (memReadU64 prop (mkt + ABI.accLamportsOffset) = memReadU64 u.mem (mkt + ABI.accLamportsOffset) ∧
      memReadU64 prop (mkt + ABI.accDataLenOffset) = memReadU64 u.mem (mkt + ABI.accDataLenOffset) ∧
      (∀ j < 32, prop (AccountView.ownerPtr mkt + UInt64.ofNat j) =
        u.mem (AccountView.ownerPtr mkt + UInt64.ofNat j)) ∧
      memReadU64 prop (AccountView.dataPtr mkt + MktOff.insurance) =
        P.readU64 (AccountView.dataPtr mkt + MktOff.insurance) - payout ∧
      (∀ off < 464, ¬ (MktOff.insurance.toNat ≤ off ∧ off < MktOff.insurance.toNat + 8) →
        prop (AccountView.dataPtr mkt + UInt64.ofNat off) =
          P.mem (AccountView.dataPtr mkt + UInt64.ofNat off))) ∧
    (memReadU64 prop (vault + ABI.accLamportsOffset) = memReadU64 u.mem (vault + ABI.accLamportsOffset) ∧
      memReadU64 prop (vault + ABI.accDataLenOffset) = memReadU64 u.mem (vault + ABI.accDataLenOffset) ∧
      (∀ j < 32, prop (AccountView.ownerPtr vault + UInt64.ofNat j) =
        u.mem (AccountView.ownerPtr vault + UInt64.ofNat j)) ∧
      memReadU64 prop (AccountView.dataPtr vault + 64) = splBalance P vault - payout ∧
      (∀ off < 165, ¬ (64 ≤ off ∧ off < 72) →
        prop (AccountView.dataPtr vault + UInt64.ofNat off) =
          P.mem (AccountView.dataPtr vault + UInt64.ofNat off))) ∧
    (memReadU64 prop (destTok + ABI.accLamportsOffset) = memReadU64 u.mem (destTok + ABI.accLamportsOffset) ∧
      memReadU64 prop (destTok + ABI.accDataLenOffset) = memReadU64 u.mem (destTok + ABI.accDataLenOffset) ∧
      (∀ j < 32, prop (AccountView.ownerPtr destTok + UInt64.ofNat j) =
        u.mem (AccountView.ownerPtr destTok + UInt64.ofNat j)) ∧
      memReadU64 prop (AccountView.dataPtr destTok + 64) = splBalance P destTok + payout ∧
      (∀ off < 165, ¬ (64 ≤ off ∧ off < 72) →
        prop (AccountView.dataPtr destTok + UInt64.ofNat off) =
          P.mem (AccountView.dataPtr destTok + UInt64.ofNat off))) := by
  let views := [dex, mkt, pool, destTok, mint, vault, tokProg]
  let call := (WL P dex mkt pool destTok mint vault tokProg).call
  let inv := call.inv u
  let specs := cpiCalleeAccSpecs u.mem inv
  have hSt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hWins : ∀ a ∈ views, AccWindow a := fun a ha => AccWindow.of_inAccMem88 (hMems a ha)
  have hCall : calleeLinkedProgramCpiHandler (accKey P percProg) Core.dispatch fallback u.mem inv =
      (0, proposal call u) := by
    have hS := spec.ok.success
    rw [spec.wire.handler, hHand] at hS
    exact hS
  obtain ⟨cs, cs', hM, hv, hDisp, hPropEq⟩ :=
    calleeLinkedProgramCpiHandler_callee_ok (accKey P percProg) Core.dispatch fallback u.mem
      (proposal call u) inv (progInv_of_wire hHi hProgMem spec.wire) hCall
  have hv9 : ValidSerializedInput cs ACC_MEM_LO specs 9 := by
    have hdl : inv.dataLen = 9 := spec.wire.dataLen
    rw [← hdl]
    exact hv
  have hResOk : cpiPrivilegesValid u.mem inv = true := spec.ok.privileges
  obtain ⟨hRes, hLenI, hSpecs, hNdI, hInfos⟩ := cpi7_resolve_positional spec.wire hHi hWins hNodup
  obtain ⟨hSLen, hIAll, hSlotSpan, hSlotStr, _, _⟩ := cpi7_slot_str_disj hHi hWins hNodup hM spec.wire
  have hSLen' : specs.length = 7 := hSLen
  obtain ⟨hSh, hDisjViews, _⟩ := cpi7_views_geom hHi hMems hLens hSlotsDisj spec.wire hLenI hInfos
  obtain ⟨hND, hKeys, hOwns, hDLens, _, _, _, _, _, _, _, _⟩ :=
    cpi7_valid_slot_meta spec.wire hHi hWins hNodup hResOk hM
  obtain ⟨hOp, hAmt⟩ := cpi7_ix_read spec.wire (by rw [spec.wire.dataLen]) hBytes hM
  have hF := marshalCpiCalleeState_fields hM
  have h10240 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hU64 : UInt64.size = 2 ^ 64 := rfl
  have hMI : MktOff.insurance.toNat + 8 ≤ 464 := by decide
  have hVL : (AccountView.dataPtr vault).toNat + 165 + 10240 < 2 ^ 64 := by
    have h := (hLens vault (by simp)).1
    rw [hVaultLen] at h
    exact h
  have hDelCs : cs.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 72) = 0 :=
    (cpi7_readU32_data spec.wire hHi hMems hNodup hM 5 (by decide) rfl hIAll.2.2.2.2.2.1
      (hVaultLen.symm ▸ by decide) (by
        have : (72 : UInt64).toNat = 72 := rfl
        omega)).trans hVaultDel0
  have hNnCs : cs.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 109) = 0 :=
    (cpi7_readU32_data spec.wire hHi hMems hNodup hM 5 (by decide) rfl hIAll.2.2.2.2.2.1
      (hVaultLen.symm ▸ by decide) (by
        have : (109 : UInt64).toNat = 109 := rfl
        omega)).trans hVaultNN
  have hDLOfSpec : ∀ (k : Nat) (hk : k < 7),
      (specs[k]'(hSLen'.symm ▸ hk)).dataLen = cs.readU64 (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset) :=
    fun k hk => by
      have hsp := hv9.slotsValid k (hSLen'.symm ▸ hk)
      unfold ValidAccSlot at hsp
      have hdk : (specs[k]'(hSLen'.symm ▸ hk)).isDup = false := (hND ⟨k, hk⟩).2
      simp only [hdk, Bool.false_eq_true, ↓reduceIte] at hsp
      exact hsp.2.2.2.2.2.2.2.1.symm
  obtain ⟨hCs0Tot, hCs0Vlt, hCs1Ins, hCs0Out, hCs1Out, ⟨hCs5Bal, hCs5Out⟩, ⟨hCs3Bal, hCs3Out⟩⟩ :=
    core_withdraw_cs_post hv9 hSLen' hF.2.2.1 hF.2.2.2.2.2 (fun k => (hND k).2)
      (hKeys.2.2.2.2.2.2.trans hTokId) hOp hAmt hDelCs hNnCs
      ((hDLOfSpec 3 (by decide) ▸ hDLens.2.2.1 ▸ hDestLen).symm ▸ by decide)
      ((hDLOfSpec 4 (by decide) ▸ hDLens.2.2.2.1 ▸ hMintLen).symm ▸ by decide)
      ((hDLOfSpec 5 (by decide) ▸ hDLens.2.2.2.2 ▸ hVaultLen).symm ▸ by decide) hDisp
  have hLamCs : ∀ (k : Nat) (hk : k < 7) (v : AccountView) (pI : Ptr),
      inv.infos[k]? = some (expectedCpiInfo P pI v) →
      cs.readU64 (accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset) =
        memReadU64 u.mem (v + ABI.accLamportsOffset) := fun k hk v pI hIk => by
    have hsp := hv9.slotsValid k (hSLen'.symm ▸ hk)
    unfold ValidAccSlot at hsp
    have hdk : (specs[k]'(hSLen'.symm ▸ hk)).isDup = false := (hND ⟨k, hk⟩).2
    simp only [hdk, Bool.false_eq_true, ↓reduceIte] at hsp
    have hSpecK : specs[k]'(hSLen'.symm ▸ hk) = cpiCalleeAccSpec u.mem inv (inv.infos[k]'(hLenI.symm ▸ hk)) := by
      dsimp only [specs, inv, call]
      simp only [hSpecs, List.getElem_map]
    obtain ⟨_, hI⟩ := List.getElem_of_getElem? hIk
    rw [hsp.2.2.2.2.2.2.1, hSpecK, hI]
    rfl
  have hSlotRB : ∀ (k : Nat) (hk : k < 7) (v : AccountView) (pI : Ptr),
      inv.infos[k]? = some (expectedCpiInfo P pI v) →
      (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat)[k]? = some (expectedCpiMeta v 1 0) →
      memReadU64 (proposal call u) (v + ABI.accLamportsOffset) =
        cs'.readU64 (accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset) ∧
      memReadU64 (proposal call u) (v + ABI.accDataLenOffset) =
        cs'.readU64 (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset) ∧
      (∀ j < 32, proposal call u (AccountView.ownerPtr v + UInt64.ofNat j) =
        cs'.mem (accPtr ACC_MEM_LO specs k + ABI.accOwnerOffset + UInt64.ofNat j)) ∧
      (∀ off < (P.readU64 (v + ABI.accDataLenOffset)).toNat,
        proposal call u (AccountView.dataPtr v + UInt64.ofNat off) =
          cs'.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs k) + UInt64.ofNat off)) := by
    intro k hk v pI hIk hMk
    have hkI : k < inv.infos.length := hLenI.symm ▸ hk
    have hW := cpi7_slot_allows_write spec.wire hHi hWins hNodup hResOk hk hMk hIk hkI
    have hR := commitCpiCalleeWritable_slot_readback (cs' := cs') (views := views) hM hRes
      hLenI hNdI hSh hDisjViews hkI hW
    obtain ⟨_, hI⟩ := List.getElem_of_getElem? hIk
    dsimp only [inv, call] at hI
    rw [hPropEq]
    simp only [hI, expectedCpiInfo] at hR
    have hL8 : v + ABI.accLamportsOffset + 8 = v + ABI.accDataLenOffset := by
      rw [UInt64.add_assoc]
      rfl
    rw [hL8] at hR
    exact ⟨hR.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2⟩
  have hMW := spec.wire.metas
  obtain ⟨hP0L, hP0D, hP0O, hP0B⟩ := hSlotRB 0 (by decide) dex _ hIAll.1 (hMW.symm ▸ rfl)
  obtain ⟨hP1L, hP1D, hP1O, hP1B⟩ := hSlotRB 1 (by decide) mkt _ hIAll.2.1 (hMW.symm ▸ rfl)
  obtain ⟨hP3L, hP3D, hP3O, hP3B⟩ := hSlotRB 3 (by decide) destTok _ hIAll.2.2.2.1 (hMW.symm ▸ rfl)
  obtain ⟨hP5L, hP5D, hP5O, hP5B⟩ := hSlotRB 5 (by decide) vault _ hIAll.2.2.2.2.2.1 (hMW.symm ▸ rfl)
  have hCK : ∀ (k : Nat) (hk : k < 7) (v : AccountView) (n : UInt64) (m : Nat),
      88 + (P.readU64 (v + ABI.accDataLenOffset)).toNat ≤ (specs[k]'(hSLen'.symm ▸ hk)).stride.toNat →
      P.readU64 (v + ABI.accDataLenOffset) = n → n.toNat = m →
      (accPtr ACC_MEM_LO specs k).toNat + 88 + m < 2 ^ 64 := fun k hk v n m hStr hLn hm => by
    have h := (hSlotSpan k hk _ hStr).2
    rw [hLn, hm] at h
    exact Nat.add_assoc _ _ _ ▸ h
  have hC0 := hCK 0 (by decide) dex 136 136 (hSlotStr 0 (by decide) dex _ rfl rfl) hDexLen rfl
  have hC1 := hCK 1 (by decide) mkt 464 464 (hSlotStr 1 (by decide) mkt _ rfl rfl) hMktLen rfl
  have hC3 := hCK 3 (by decide) destTok 165 165 (hSlotStr 3 (by decide) destTok _ rfl rfl) hDestLen rfl
  have hC5 := hCK 5 (by decide) vault 165 165 (hSlotStr 5 (by decide) vault _ rfl rfl) hVaultLen rfl
  have hDT : DexOff.totalInsurance.toNat = 104 := rfl
  have hDV : DexOff.vaultBalance.toNat = 88 := rfl
  obtain ⟨h0L, h0D, h0O⟩ := hdr_kept_of_cs_keep (k := 0) (by omega) spec.wire hHi (hMems dex (by simp))
    (by omega) (hLamCs 0 (by decide) dex _ hIAll.1) hDLens.1 fun x hx =>
      hCs0Out x ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (by omega)⟩ (noIn_hdr (by omega) hx) (noIn_hdr (by omega) hx)
  obtain ⟨h1L, h1D, h1O⟩ := hdr_kept_of_cs_keep (k := 1) (by omega) spec.wire hHi (hMems mkt (by simp))
    (by omega) (hLamCs 1 (by decide) mkt _ hIAll.2.1) hDLens.2.1 fun x hx =>
      hCs1Out x ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (by omega)⟩ (noIn_hdr (by omega) hx)
  have hDL : ∀ (v : AccountView) (hv : v ∈ views) (n : UInt64),
      P.readU64 (v + ABI.accDataLenOffset) = n →
      (AccountView.dataPtr v).toNat + n.toNat + 10240 < 2 ^ 64 := fun v hv n hLn => by
    have h := (hLens v hv).1
    rw [hLn, h10240] at h
    exact h
  have hDexDL : (AccountView.dataPtr dex).toNat + 136 + 10240 < 2 ^ 64 := hDL dex (by simp [views]) 136 hDexLen
  have hMktDL : (AccountView.dataPtr mkt).toNat + 464 + 10240 < 2 ^ 64 := hDL mkt (by simp [views]) 464 hMktLen
  have hDstDL : (AccountView.dataPtr destTok).toNat + 165 + 10240 < 2 ^ 64 := hDL destTok (by simp [views]) 165 hDestLen
  have hD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 0) (by omega)
  have hD1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 1) (by omega)
  have h64 : (64 : UInt64).toNat = 64 := rfl
  rw [hDexLen] at hP0B
  rw [hMktLen] at hP1B
  have hBal5Eq : splBalance cs (accPtr ACC_MEM_LO specs 5) = splBalance P vault :=
    cpi7_readU64_data spec.wire hHi hMems hNodup hM 5 (by decide) rfl hIAll.2.2.2.2.2.1 (off := 64)
      (hVaultLen.symm ▸ by decide) (by omega)
  have hBal3Eq : splBalance cs (accPtr ACC_MEM_LO specs 3) = splBalance P destTok :=
    cpi7_readU64_data spec.wire hHi hMems hNodup hM 3 (by decide) rfl hIAll.2.2.2.1 (off := 64)
      (hDestLen.symm ▸ by decide) (by omega)
  refine ⟨⟨hP0L.trans h0L, hP0D.trans h0D,
      owner_prop_of_cs_eq spec.wire hHi (hMems dex (by simp)) (by omega) hP0O (h0O.trans hOwns.1),
      (prop_readU64_of_bytes (len := 136) (by omega) (by omega) (by decide) hP0B).trans
        (hCs0Tot.trans (congrArg (· - payout)
        (cpi7_readU64_data spec.wire hHi hMems hNodup hM 0 (by decide) rfl hIAll.1
          (hDexLen.symm ▸ by decide) (by omega)))),
      (prop_readU64_of_bytes (len := 136) (by omega) (by omega) (by decide) hP0B).trans
        (hCs0Vlt.trans (congrArg (· - payout)
        (cpi7_readU64_data spec.wire hHi hMems hNodup hM 0 (by decide) rfl hIAll.1
          (hDexLen.symm ▸ by decide) (by omega)))),
      fun off hoff hnt hnv => ?_⟩,
    ⟨hP1L.trans h1L, hP1D.trans h1D,
      owner_prop_of_cs_eq spec.wire hHi (hMems mkt (by simp)) (by omega) hP1O (h1O.trans hOwns.2.1),
      (prop_readU64_of_bytes (len := 464) (by omega) (by omega) (by decide) hP1B).trans
        (hCs1Ins.trans (congrArg (· - payout)
        (cpi7_readU64_data spec.wire hHi hMems hNodup hM 1 (by decide) rfl hIAll.2.1
          (hMktLen.symm ▸ by decide) (by omega)))),
      fun off hoff hnm => ?_⟩,
    spl_slot_prop_pack spec.wire hHi hMems hNodup hLens hM hSLen' (k := 5) (by decide) rfl
      hIAll.2.2.2.2.2.1 hVaultLen hC5 (hLamCs 5 (by decide) vault _ hIAll.2.2.2.2.2.1)
      hDLens.2.2.2.2 hOwns.2.2.2.2 hP5L hP5D hP5O hP5B (hBal5Eq ▸ hCs5Bal) hCs5Out,
    spl_slot_prop_pack spec.wire hHi hMems hNodup hLens hM hSLen' (k := 3) (by decide) rfl
      hIAll.2.2.2.1 hDestLen hC3 (hLamCs 3 (by decide) destTok _ hIAll.2.2.2.1)
      hDLens.2.2.1 hOwns.2.2.1 hP3L hP3D hP3O hP3B (hBal3Eq ▸ hCs3Bal) hCs3Out⟩
  · have hO0 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + UInt64.ofNat off).toNat =
        (accPtr ACC_MEM_LO specs 0).toNat + 88 + off := (u64_add_ofNat_toNat_noWrap (by omega)).trans (by omega)
    have hT0 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalInsurance).toNat =
        (accPtr ACC_MEM_LO specs 0).toNat + 88 + DexOff.totalInsurance.toNat :=
      (u64_add_toNat_noWrap (by omega)).trans (by omega)
    have hV0 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance).toNat =
        (accPtr ACC_MEM_LO specs 0).toNat + 88 + DexOff.vaultBalance.toNat :=
      (u64_add_toNat_noWrap (by omega)).trans (by omega)
    have hOffT : (UInt64.ofNat off).toNat = off := UInt64.toNat_ofNat_of_lt (by omega)
    exact (hP0B off hoff).trans ((hCs0Out _ ⟨by omega, by omega⟩ (fun hIn => by
        unfold inSpan at hIn
        omega) (fun hIn => by
        unfold inSpan at hIn
        omega)).trans (cpi7_data_byte spec.wire hHi hMems hNodup hM 0 (by decide) rfl hIAll.1
        (off := UInt64.ofNat off) (by
        rw [hDexLen, hOffT]
        exact hoff) (by omega)))
  · have hO1 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat off).toNat =
        (accPtr ACC_MEM_LO specs 1).toNat + 88 + off := (u64_add_ofNat_toNat_noWrap (by omega)).trans (by omega)
    have hI1 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.insurance).toNat =
        (accPtr ACC_MEM_LO specs 1).toNat + 88 + MktOff.insurance.toNat :=
      (u64_add_toNat_noWrap (by omega)).trans (by omega)
    have hOffT : (UInt64.ofNat off).toNat = off := UInt64.toNat_ofNat_of_lt (by omega)
    exact (hP1B off hoff).trans ((hCs1Out _ ⟨by omega, by omega⟩ (fun hIn => by
        unfold inSpan at hIn
        omega)).trans (cpi7_data_byte spec.wire hHi hMems hNodup hM 1 (by decide) rfl hIAll.2.1
        (off := UInt64.ofNat off) (by
        rw [hMktLen, hOffT]
        exact hoff) (by omega)))

#print axioms direct_withdraw_proposal_post

end Percolator.Verify.TypedInsDelayedExitDirectProp

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitDirectProp."
