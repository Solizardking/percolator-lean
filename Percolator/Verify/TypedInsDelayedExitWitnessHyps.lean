import Percolator.Verify.TypedInsDelayedExitCommonWd1
import Percolator.Verify.TypedInsDelayedExitCommonWd2
import Percolator.Verify.TypedInsDelayedExitCommonWd3
import LeanSVM.Verify.Hygiene

/-!
# Concrete LP A Final `Withdraw(400)` Hypotheses (`EndToEndPoolHyps 0`) (Issue #148)

Instantiates `FixtureWdInputs` and `EndToEndPoolHyps 0` on `serializeLinkedInsTx (fChain3 stSl)
fMetasW fSgW fIxW fModProg fCoreProg` for both witnesses (`stSl = 0` and `stSl = 100`) using
`common_wd_part1`/`part2`/`part3` with zero kernel evaluation of `serializeMem`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitWitnessHyps

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedInsWithdrawExists Percolator.Verify.TypedCoreCpiDischarge
  Percolator.Verify.TypedInsDelayedExitBridge Percolator.Verify.TypedInsDelayedExitFixture
  Percolator.Verify.TypedInsDelayedExitStepsA Percolator.Verify.TypedInsDelayedExitTxGeom
  Percolator.Verify.TypedInsDelayedExitCommonBytes
  Percolator.Verify.TypedInsDelayedExitCommonSlots
  Percolator.Verify.TypedInsDelayedExitCommonWd1
  Percolator.Verify.TypedInsDelayedExitCommonWd2
  Percolator.Verify.TypedInsDelayedExitCommonWd3

private theorem zero_gt_elim {x : UInt64} {P : Prop} (hz : x = 0) (h : x > 0) : P := by
  rw [hz] at h
  exact (UInt64.not_lt_zero h).elim

private theorem txAccSpecsAux_isDup_false {c : Chain} {allMetas : List TxAccMeta}
    {sg : List Pubkey} {seen : List Pubkey} {ms : List TxAccMeta}
    (hDisj : ∀ m ∈ ms, m.key ∉ seen) (hNodup : (ms.map TxAccMeta.key).Nodup) :
    ∀ s ∈ txAccSpecsAux c allMetas sg seen ms, s.isDup = false := by
  induction ms generalizing seen with
  | nil =>
    intro s hs
    cases hs
  | cons m rest ih =>
    unfold txAccSpecsAux
    have hNone : findKeyIdx m.key seen.reverse = none :=
      findKeyIdx_eq_none_of_forall_ne m.key seen.reverse (fun pk hpk hEq => by
        subst hEq
        exact hDisj m (List.Mem.head _) (List.mem_reverse.mp hpk))
    dsimp only
    rw [hNone]
    simp only [List.mem_cons]
    rintro s (rfl | hs)
    · rfl
    · rw [List.map_cons, List.nodup_cons] at hNodup
      refine ih (fun x hx hIn => ?_) hNodup.2 s hs
      simp only [List.mem_cons] at hIn
      rcases hIn with hEq | hIn
      · exact hNodup.1 (List.mem_map.mpr ⟨x, hx, hEq⟩)
      · exact hDisj x (List.Mem.tail _ hx) hIn

theorem txAccSpecs_nd_of_nodup {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    (hNodup : (metas.map TxAccMeta.key).Nodup) (k : Nat) (hk : k < metas.length) :
    ((txAccSpecs c metas sg)[k]'(by
      rw [txAccSpecs_length]
      exact hk)).isDup = false :=
  txAccSpecsAux_isDup_false (fun _ _ h => List.not_mem_nil h) hNodup _ (List.getElem_mem _)

private theorem find_wAcct_neg {k own t : Pubkey} {d : ByteArray} {xs : List ChainAcct}
    (h : (k == t) = false) :
    (wAcct k own d :: xs).find? (fun a => a.key == t) = xs.find? (fun a => a.key == t) := by
  simp only [List.find?_cons, wAcct, h]

private theorem find_wAcct_pos {k own : Pubkey} {d : ByteArray} {xs : List ChainAcct} :
    (wAcct k own d :: xs).find? (fun a => a.key == k) = some (wAcct k own d) := by
  simp only [List.find?_cons, wAcct, beq_self_eq_true]

theorem fChain3_accts_w (stSl : UInt64) :
    (fChain3 stSl).accts fInsPool = some (wAcct fInsPool fModProg (fPoolData 0 1 1900)) ∧
    (fChain3 stSl).accts fRecA = some (wAcct fRecA fModProg (fRecAReqData stSl)) ∧
    (fChain3 stSl).accts fOwnerA = some (wAcct fOwnerA systemProgId .empty) ∧
    (fChain3 stSl).accts fDexKey = some (wAcct fDexKey fCoreProg (fDexData 5800 3800)) ∧
    (fChain3 stSl).accts fMktKey = some (wAcct fMktKey fCoreProg (fMktData 3800)) ∧
    (fChain3 stSl).accts fDestA = some (wAcct fDestA splTokenProgId (fTokData fOwnerA 100)) ∧
    (fChain3 stSl).accts fMintKey = some (wAcct fMintKey splTokenProgId fMintData) ∧
    (fChain3 stSl).accts fVaultKey =
      some (wAcct fVaultKey splTokenProgId (fTokData fVaultKey 9800)) ∧
    (fChain3 stSl).accts splTokenProgId = some (wAcct splTokenProgId systemProgId .empty) ∧
    (fChain3 stSl).accts fCoreProg = some (wAcct fCoreProg systemProgId .empty) := by
  unfold fChain3 fChainOf fAcctsOf
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [find_wAcct_neg (by decide +kernel), find_wAcct_pos]
  · repeat rw [find_wAcct_neg (by decide +kernel)]
    exact find_wAcct_pos
  · repeat rw [find_wAcct_neg (by decide +kernel)]
    exact find_wAcct_pos
  · repeat rw [find_wAcct_neg (by decide +kernel)]
    exact find_wAcct_pos
  · exact find_wAcct_pos
  · repeat rw [find_wAcct_neg (by decide +kernel)]
    exact find_wAcct_pos
  · repeat rw [find_wAcct_neg (by decide +kernel)]
    exact find_wAcct_pos
  · repeat rw [find_wAcct_neg (by decide +kernel)]
    exact find_wAcct_pos
  · repeat rw [find_wAcct_neg (by decide +kernel)]
    exact find_wAcct_pos
  · repeat rw [find_wAcct_neg (by decide +kernel)]
    exact find_wAcct_pos

theorem fRecAReq_fields {stSl : UInt64} (hSt : stSl = 0 ∨ stSl = 2900) :
    let d := fRecAReqData stSl
    d.size = 136 ∧
    byteArrayReadU32 d InsRecOff.magic.toNat = MAGIC_INS_RECPT ∧
    byteArrayReadPubkey d InsRecOff.pool.toNat = fInsPool ∧
    byteArrayReadPubkey d InsRecOff.owner.toNat = fOwnerA ∧
    byteArrayReadU64 d InsRecOff.shares.toNat = 400 ∧
    byteArrayReadU64 d InsRecOff.pendingWithdrawShares.toNat = 400 ∧
    byteArrayReadU64 d InsRecOff.withdrawUnlockSlot.toNat = 5700 ∧
    byteArrayReadU64 d InsRecOff.exitCapPayout.toNat = 800 := by
  rcases hSt with rfl | rfl
  · decide +kernel
  · decide +kernel

theorem aInputs {stSl : UInt64} (hSt : stSl = 0 ∨ stSl = 2900) :
    FixtureWdInputs (fChain3 stSl) fMetasW fSgW fIxW fRecA fOwnerA fDestA (fRecAReqData stSl)
      3800 1900 3800 5800 100 9800 400 800 := by
  have hB : AgaveTxBounds (fChain3 stSl) fMetasW fSgW fIxW := by
    rcases hSt with rfl | rfl
    · exact boundsW0
    · exact boundsW2900
  have hRF := fRecAReq_fields hSt
  have hAc := fChain3_accts_w stSl
  exact
    { bounds := hB, metasEq := rfl, sgEq := rfl, ixEq := rfl
      nd := fun k => txAccSpecs_nd_of_nodup (metas := fMetasW) (by decide +kernel) k.val k.isLt
      keysNodup := by decide +kernel
      a0 := hAc.1, a1 := hAc.2.1, a2 := hAc.2.2.1, a3 := hAc.2.2.2.1, a4 := hAc.2.2.2.2.1
      a5 := hAc.2.2.2.2.2.1, a6 := hAc.2.2.2.2.2.2.1, a7 := hAc.2.2.2.2.2.2.2.1
      a8 := hAc.2.2.2.2.2.2.2.2.1, a9 := hAc.2.2.2.2.2.2.2.2.2
      recSz := hRF.1, recMag := hRF.2.1, recPool := hRF.2.2.1, recOwner := hRF.2.2.2.1
      burnOk := Or.inr rfl, ownerOk := Or.inr (Or.inl rfl)
      destBalOk := Or.inr (Or.inr (Or.inl rfl))
      vltSplOk := Or.inr (Or.inl rfl)
      insCashOk := Or.inr rfl, totShOk := Or.inr rfl, dexInsOk := Or.inr rfl
      dexVltOk := Or.inr rfl, burnPos := by decide
      curLeTot := by
        rw [hRF.2.2.2.2.1]
        decide
      burnLeCur := by
        rw [hRF.2.2.2.2.1]
        decide
      totPos := by decide, payoutPos := by decide, payoutLeCash := by decide
      payoutLeDexIns := by decide, payoutLeDexVlt := by decide, payoutLeVault := by decide
      destNoWrap := by decide }

/-- Full `EndToEndPoolHyps 0` on LP A's post-delay `Withdraw(400)` transaction (`stSl ∈ {0, 2900}`). -/
theorem lpA_endToEndHyps {stSl : UInt64} (hSt : stSl = 0 ∨ stSl = 2900) :
    let sW := serializeLinkedInsTx (fChain3 stSl) fMetasW fSgW fIxW fModProg fCoreProg
    let specs := txAccSpecs (fChain3 stSl) fMetasW fSgW
    let v := accPtr ACC_MEM_LO specs
    let ixS : LeanSVM.ByteSlice := ⟨afterAccsPtr ACC_MEM_LO specs + 8, 9⟩
    let pid : Ptr := afterAccsPtr ACC_MEM_LO specs + 8 + 9
    EndToEndPoolHyps 0 sW ACC_MEM_LO 10 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)
      (v 9) pid ixS 3800 ∧
    sW.readU8 (ixS.ptr + 0) = 2 ∧
    sW.readU8 (AccountView.dataPtr (v 0) + InsPoolOff.poolKind) = 0 ∧
    sW.readU64 (ixS.ptr + 1) = 400 ∧
    sW.readU64 (AccountView.dataPtr (v 0) + InsPoolOff.withdrawDelaySlots) = 2800 ∧
    sW.readU64 (AccountView.dataPtr (v 1) + InsRecOff.exitCapPayout) = 800 ∧
    wdPayNat sW ixS (AccountView.dataPtr (v 0)) (AccountView.dataPtr (v 1)) 3800 = 800 ∧
    splBalance sW (v 7) = 9800 := by
  let sW := serializeLinkedInsTx (fChain3 stSl) fMetasW fSgW fIxW fModProg fCoreProg
  have hI := aInputs hSt
  have h1 := common_wd_part1 hI (s := sW) rfl rfl rfl
  have h2 := common_wd_part2 hI (s := sW) rfl rfl
  have h3 := common_wd_part3 hI (s := sW) rfl
  dsimp only at h1 h2 h3
  have hRF := fRecAReq_fields hSt
  have hBurn : sW.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs (fChain3 stSl) fMetasW fSgW) +
      8 + 1) = 400 := h1.2.2.1.2.1
  have hTot : sW.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs (fChain3 stSl) fMetasW fSgW) 0) + InsPoolOff.totalShares) = 1900 :=
    h1.2.2.1.2.2.2.2.2.2.1
  have hDl : sW.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs (fChain3 stSl) fMetasW fSgW) 0) + InsPoolOff.withdrawDelaySlots) = 2800 :=
    h1.2.2.1.2.2.2.2.2.1
  have hPend : sW.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs (fChain3 stSl) fMetasW fSgW) 1) + InsRecOff.pendingWithdrawShares) = 400 :=
    h1.2.2.1.2.2.2.2.2.2.2.1.trans hRF.2.2.2.2.2.1
  have hUnl : sW.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs (fChain3 stSl) fMetasW fSgW) 1) + InsRecOff.withdrawUnlockSlot) = 5700 :=
    h1.2.2.1.2.2.2.2.2.2.2.2.1.trans hRF.2.2.2.2.2.2.1
  have hCap : sW.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs (fChain3 stSl) fMetasW fSgW) 1) + InsRecOff.exitCapPayout) = 800 :=
    h1.2.2.1.2.2.2.2.2.2.2.2.2.1.trans hRF.2.2.2.2.2.2.2
  have hCoreK : accKey sW (accPtr ACC_MEM_LO (txAccSpecs (fChain3 stSl) fMetasW fSgW) 9) =
      fCoreProg := h1.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPay : wdPayNat sW ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs (fChain3 stSl) fMetasW fSgW) + 8, 9⟩
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs (fChain3 stSl) fMetasW fSgW) 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs (fChain3 stSl) fMetasW fSgW) 1)) 3800 =
      800 := by
    unfold wdPayNat
    rw [hBurn, hTot, hDl, hCap, hPend]
    decide
  have hVlt9800 : splBalance sW (accPtr ACC_MEM_LO (txAccSpecs (fChain3 stSl) fMetasW fSgW) 7) = 9800 := by
    have hVF := fTokData_fields (Or.inl rfl) (Or.inr (Or.inl rfl))
    exact (wd_slotRead64 (s := sW) hI rfl 7 (by decide) hI.a7 64 (by
      change 64 + 8 ≤ (fTokData fVaultKey 9800).size
      omega)).trans hVF.2.2.2.1
  have hD0 := dataPtr_toNat_of_lt
    (a := accPtr ACC_MEM_LO (txAccSpecs (fChain3 stSl) fMetasW fSgW) 0) h3.1.2.1.2
  have hPoolTotPtr : (AccountView.dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs (fChain3 stSl) fMetasW fSgW) 0) + InsPoolOff.totalShares).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs (fChain3 stSl) fMetasW fSgW) 0).toNat + 104 := by
    have h168 := h3.1.2.2.1.2
    have h16 : InsPoolOff.totalShares.toNat = 16 := rfl
    rw [u64_add_toNat_noWrap (by omega), hD0, h16]
  have hKey9 : (AccountView.keyPtr (accPtr ACC_MEM_LO
      (txAccSpecs (fChain3 stSl) fMetasW fSgW) 9)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs (fChain3 stSl) fMetasW fSgW) 9).toNat + 8 := by
    have h88 := h3.1.2.2.2.2.2.2.2
    unfold AccountView.keyPtr
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (by omega), h8]
  refine ⟨
    { parsed := h1.1, guards := h1.2.1
      minOk := wdMinOk_legacy sW _ _ _ 3800 (by
        change (9 : UInt64) ≠ 17
        decide)
      room := ⟨by
        change 96 + 56 + 736 + 1 ≤ STACK_MEM_HI.toNat
        decide, by
        change STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat
        decide⟩
      align := by
        change STACK_MEM_HI.toNat % 8 = 0
        decide
      receiptMem := h3.1.1, poolHdr := h3.1.2.1, poolMem := h3.1.2.2.1
      cooled := fun h => zero_gt_elim h1.2.2.1.2.2.2.2.1 h
      delayed := fun _ => by
        rw [hPend, hBurn, hUnl]
        exact ⟨by decide, by decide, by
          change (5700 : UInt64) ≤ 5700
          decide⟩
      mktHdr := h3.1.2.2.2.1, mktMem := h3.1.2.2.2.2.1
      mktPoolDisj := h3.1.2.2.2.2.2.1
      mktOwn := h1.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      mktLen := h1.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      mktMagic := h1.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1
      mktId := h1.2.2.1.2.2.2.2.2.2.2.2.2.2.1
      mktCash := h1.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1
      percMem := h3.1.2.2.2.2.2.2
      handler := ⟨defaultCpiHandler, by
        rw [hCoreK]
        rfl⟩
      link := by
        rw [hCoreK]
        change ([pubkeyToBytes fCoreProg]).contains (pubkeyToBytes fCoreProg) = true
        decide +kernel
      callerLen := by
        change (pubkeyToBytes fModProg).length = 32
        decide +kernel
      noBase := rfl
      callerSlots := h1.2.2.2.1
      wDex := h1.2.2.2.2.1, wMkt := h1.2.2.2.2.2.1, wDest := h1.2.2.2.2.2.2.1
      wVault := h1.2.2.2.2.2.2.2.1, wCallerDex := h1.2.2.2.2.2.2.2.2.1
      wCallerMkt := h1.2.2.2.2.2.2.2.2.2.1, wCallerDest := h1.2.2.2.2.2.2.2.2.2.2.1
      wCallerVault := h1.2.2.2.2.2.2.2.2.2.2.2.1
      poolPda := h1.2.2.2.2.2.2.2.2.2.2.2.2.1
      poolOffCurve := h1.2.2.2.2.2.2.2.2.2.2.2.2.2
      recOut := h3.2.1
      poolOut := fun a ha => by
        dsimp only [sW] at h3 ⊢
        exact (h3.2.2.1 a ha).imp (fun hl => by omega) (fun hr => by omega)
      percClear := ⟨h3.2.2.2.2.1.imp (fun hl => by omega) (fun hr => by omega),
        h3.2.2.2.2.2.imp (fun hl => by omega) (fun hr => by omega)⟩
      coreCpi := fun payout hPE _ => by
        have hEq800 : payout = 800 := by
          apply UInt64.eq_of_toBitVec_eq
          apply BitVec.eq_of_toNat_eq
          change payout.toNat = (800 : UInt64).toNat
          rw [hPE, hPay]
          rfl
        subst hEq800
        exact h2 },
    by
      change sW.mem (_ + 0) = 2
      rw [UInt64.add_zero]
      exact h1.2.2.1.1,
    h1.2.2.1.2.2.1, hBurn, hDl, hCap, hPay, hVlt9800⟩

#print axioms lpA_endToEndHyps

end Percolator.Verify.TypedInsDelayedExitWitnessHyps

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitWitnessHyps."
