import Percolator.Verify.AbstractInsPostResolveWitnessPre
import LeanSVM.Verify.Hygiene

/-!
# Post-Resolve Multi-User Delay Step: LP B Op 2 Withdraw + Tick (Issue #174)

Executes compiled LP B `InsuranceModule.dispatch` Op 2 (`Withdraw(100)`) -> Core Op 9 -> SPL
`TransferChecked(200)` on `prChain1` (`STATUS_RESOLVED`, `totalShares`: `2000 -> 1900`, `insurance`:
`4000 -> 3800`, zero `InsCrossTxSync`), advances clock `2900 -> 5700`, and exports `lpB_trace`.
-/

set_option autoImplicit false
namespace Percolator.Verify.AbstractInsPostResolveWitnessSteps
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WitnessAuto LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator Percolator.Core Percolator.InsuranceModule Percolator.Verify.TypedChainComposition
  Percolator.Verify.TypedInsuranceSpecs Percolator.Verify.TypedCorePoolNavComplete
  Percolator.Verify.TypedCorePoolHistoryProjection Percolator.Verify.TypedAgavePoolTrace
  Percolator.Verify.TypedWithdrawQueueNiAgave Percolator.Verify.AbstractInsQueueNiSteps
  Percolator.Verify.AbstractInsQueueNiOpp Percolator.Verify.AbstractInsQueueNiTrace
  Percolator.Verify.TypedInsWithdrawExists Percolator.Verify.TypedInsDelayedExitBridge
  Percolator.Verify.TypedInsDelayedExitFixture Percolator.Verify.TypedInsDelayedExitCommonBytes
  Percolator.Verify.TypedInsDelayedExitDirectWd Percolator.Verify.TypedInsDelayedExitStepsBBytes
  Percolator.Verify.AbstractInsResolvedExitFixture Percolator.Verify.AbstractInsResolvedExitDep
  Percolator.Verify.AbstractInsResolvedExitSteps Percolator.Verify.AbstractInsPostResolveWitnessHyps
  Percolator.Verify.AbstractInsPostResolveWitnessHyps Percolator.Verify.AbstractInsPostResolveWitnessPre

local notation "dPtr" => AccountView.dataPtr
local notation "r64" => SvmState.readU64
private theorem sub_val {a b c b' c' d : UInt64} (h1 : a = b - c) (hb : b = b') (hc : c = c')
    (hsub : b' - c' = d) : a = d := by
  subst h1 hb hc
  exact hsub
private theorem spl_sub {post s : SvmState} {v d : UInt64} (h1 : splBalance post v = splBalance s v - 200)
    (h2 : splBalance s v = 4000) (h3 : (4000 : UInt64) - 200 = d) :
    post.readU64 (dPtr v + SPL_TOKEN_AMOUNT_OFF) = d := by
  unfold splBalance at h1 h2
  rw [h1, h2, h3]
private def prSpecsB : List SerializedAccSpec := [mkSpec fInsPool fModProg false true false 168,
  mkSpec fRecB fModProg false true false 136, mkSpec fOwnerB systemProgId true false false 0,
  mkSpec fDexKey fCoreProg false true false 136, mkSpec fMktKey fCoreProg false true false 464,
  mkSpec fSrcB splTokenProgId false true false 165, mkSpec fMintKey splTokenProgId false false false 82,
  mkSpec fVaultKey splTokenProgId false true false 165, mkSpec splTokenProgId systemProgId false false true 0,
  mkSpec fCoreProg systemProgId false false true 0]
private abbrev vB := accPtr ACC_MEM_LO prSpecsB
private def prDpB : List PrDp := [mkDp (rPoolPieces 0 1 2000) fInsPool fModProg false true false 168,
  mkDp prRecB0 fRecB fModProg false true false 136, mkDp [] fOwnerB systemProgId true false false 0,
  mkDp (rDexPieces 4000 0 4000) fDexKey fCoreProg false true false 136,
  mkDp (prMktP 4000) fMktKey fCoreProg false true false 464,
  mkDp (rTokPieces fOwnerB 5000) fSrcB splTokenProgId false true false 165,
  mkDp rMintPieces fMintKey splTokenProgId false false false 82,
  mkDp (rTokPieces fVaultKey 4000) fVaultKey splTokenProgId false true false 165,
  mkDp [] splTokenProgId systemProgId false false true 0, mkDp [] fCoreProg systemProgId false false true 0]
private def s2Fast :=
  fastSerializeLinkedInsTx prChain1 prSpecsB prDpB 10 (totalAccsBytes prSpecsB) fIxB fModProg fCoreProg
private theorem s2_specs : txAccSpecs prChain1 fMetasB fSgB = prSpecsB := by decide +kernel
private theorem s2_fast : serializeLinkedInsTx prChain1 fMetasB fSgB fIxB fModProg fCoreProg = s2Fast := by
  have hZL : (fMetasB.zip prSpecsB).length = 10 := rfl
  have hDL : prDpB.length = 10 := rfl
  refine fastSerializeMem_eq_serializeLinkedInsTx _ _ _ _ _ _ prSpecsB prDpB 10 (totalAccsBytes prSpecsB)
    s2_specs (by decide) (fun j _ _ => ?_) (by decide) rfl
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  all_goals exact ⟨rfl, rfl, rfl⟩
private theorem s2_1 : WdP1 s2Fast prSpecsB 4000 := by decide +kernel
private theorem s2_2a : WdP2a s2Fast prSpecsB := by decide +kernel
private theorem s2_2b1 : WdP2b1 s2Fast prSpecsB 200 := by decide +kernel
private theorem s2_2b2 : WdP2b2 s2Fast prSpecsB 200 := by decide +kernel
private theorem s2_m : WdMProp s2Fast prSpecsB := ⟨by decide +kernel, by decide +kernel, by decide +kernel,
  by decide +kernel, by decide, by decide +kernel, by decide +kernel⟩

private theorem pr_diffs :
    ((∀ j : Fin 168, ¬(16 ≤ j.val ∧ j.val < 24) → ¬(16 ≤ j.val ∧ j.val < 24) →
      byteArrayRead (baOfPieces (rPoolPieces 0 1 2000)) j.val =
        byteArrayRead (baOfPieces (rPoolPieces 0 1 1900)) j.val) ∧
      (∀ d : Fin 8, u64Byte 1900 d.val = byteArrayRead (baOfPieces (rPoolPieces 0 1 1900)) (16 + d.val))) ∧
    ((∀ j : Fin 136, ¬(104 ≤ j.val ∧ j.val < 112) → ¬(88 ≤ j.val ∧ j.val < 96) →
      byteArrayRead (baOfPieces (rDexPieces 4000 0 4000)) j.val =
        byteArrayRead (baOfPieces (rDexPieces 3800 0 3800)) j.val) ∧
      (∀ d : Fin 8, u64Byte 3800 d.val = byteArrayRead (baOfPieces (rDexPieces 3800 0 3800)) (104 + d.val)) ∧
      (∀ d : Fin 8, u64Byte 3800 d.val = byteArrayRead (baOfPieces (rDexPieces 3800 0 3800)) (88 + d.val))) ∧
    ((∀ j : Fin 464, ¬(184 ≤ j.val ∧ j.val < 192) → ¬(184 ≤ j.val ∧ j.val < 192) →
      byteArrayRead (baOfPieces (prMktP 4000)) j.val = byteArrayRead (baOfPieces (prMktP 3800)) j.val) ∧
      (∀ d : Fin 8, u64Byte 3800 d.val = byteArrayRead (baOfPieces (prMktP 3800)) (184 + d.val))) ∧
    ((∀ j : Fin 165, ¬(64 ≤ j.val ∧ j.val < 72) → ¬(64 ≤ j.val ∧ j.val < 72) →
      byteArrayRead (baOfPieces (rTokPieces fVaultKey 4000)) j.val =
        byteArrayRead (baOfPieces (rTokPieces fVaultKey 3800)) j.val) ∧ (∀ d : Fin 8,
      u64Byte 3800 d.val = byteArrayRead (baOfPieces (rTokPieces fVaultKey 3800)) (64 + d.val))) := by decide +kernel

private theorem pr_bndB : AgaveTxBounds prChain1 fMetasB fSgB fIxB :=
  mkBnd (by decide) (by decide +kernel) (by decide +kernel)
private theorem s2_mem : s2Fast.mem = (serializeTx prChain1 fMetasB fSgB fIxB fModProg).mem := by
  change s2Fast.mem = (serializeLinkedInsTx prChain1 fMetasB fSgB fIxB fModProg fCoreProg).mem
  rw [s2_fast]

private abbrev S2Slot (post : SvmState) (k sz : Nat) (szU o1 o2 v1 v2 : UInt64) (a1 b1 a2 b2 : Nat) : Prop :=
  accOwner post (vB k) = accOwner s2Fast (vB k) ∧
  post.readU64 (vB k + ABI.accLamportsOffset) = s2Fast.readU64 (vB k + ABI.accLamportsOffset) ∧
  post.readU64 (vB k + ABI.accDataLenOffset) = szU ∧
  post.readU64 (dPtr (vB k) + o1) = v1 ∧ post.readU64 (dPtr (vB k) + o2) = v2 ∧
  (∀ off < sz, ¬(a1 ≤ off ∧ off < b1) → ¬(a2 ≤ off ∧ off < b2) →
    post.mem (dPtr (vB k) + UInt64.ofNat off) = s2Fast.mem (dPtr (vB k) + UInt64.ofNat off))

private theorem s2_exec :
    ∃ postB, InsuranceModule.dispatch ACC_MEM_LO s2Fast = .ok () postB ∧
      S2Slot postB 0 168 168 InsPoolOff.totalShares InsPoolOff.totalShares 1900 1900 16 24 16 24 ∧
      S2Slot postB 3 136 136 DexOff.totalInsurance DexOff.vaultBalance 3800 3800
        DexOff.totalInsurance.toNat (DexOff.totalInsurance.toNat + 8)
        DexOff.vaultBalance.toNat (DexOff.vaultBalance.toNat + 8) ∧
      S2Slot postB 4 464 464 MktOff.insurance MktOff.insurance 3800 3800
        MktOff.insurance.toNat (MktOff.insurance.toNat + 8)
        MktOff.insurance.toNat (MktOff.insurance.toNat + 8) ∧
      S2Slot postB 7 165 165 SPL_TOKEN_AMOUNT_OFF SPL_TOKEN_AMOUNT_OFF 3800 3800 64 72 64 72 := by
  have h5 : r64 s2Fast (dPtr (vB 0) + InsPoolOff.withdrawDelaySlots) = 2800 ∧
      r64 s2Fast (afterAccsPtr ACC_MEM_LO prSpecsB + 8 + 1) = 100 ∧
      r64 s2Fast (dPtr (vB 0) + InsPoolOff.totalShares) = 2000 ∧
      r64 s2Fast (dPtr (vB 1) + InsRecOff.exitCapPayout) = 200 ∧
      r64 s2Fast (dPtr (vB 1) + InsRecOff.pendingWithdrawShares) = 100 ∧
      r64 s2Fast (dPtr (vB 3) + DexOff.totalInsurance) = 4000 ∧
      r64 s2Fast (dPtr (vB 3) + DexOff.vaultBalance) = 4000 ∧
      r64 s2Fast (dPtr (vB 4) + MktOff.insurance) = 4000 ∧ splBalance s2Fast (vB 7) = 4000 := by decide +kernel
  have hPay : wdPayNat s2Fast ⟨afterAccsPtr ACC_MEM_LO prSpecsB + 8, 9⟩
      (dPtr (vB 0)) (dPtr (vB 1)) 4000 = 200 := by
    unfold wdPayNat capNat floorMulDiv
    rw [h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2.1]
    decide
  obtain ⟨postB, hDispB, _, hP, hD, hMk, hV, _⟩ := direct_withdraw_exec_and_readback
    (mk_directHyps 4000 200 pr_bndB rfl rfl s2_specs s2_mem (by decide +kernel) s2_1 s2_2a s2_2b1 s2_2b2 s2_m hPay rfl)
  have hP1 := sub_val (d := 1900) hP.2.2.2.1 h5.2.2.1 h5.2.1 (by decide)
  have hMk1 := sub_val (d := 3800) hMk.2.2.2.1 h5.2.2.2.2.2.2.2.1 rfl (by decide)
  have hV1 := spl_sub (d := 3800) hV.2.2.2.1 h5.2.2.2.2.2.2.2.2 (by decide)
  exact ⟨postB, hDispB,
    ⟨hP.1, hP.2.1, hP.2.2.1, hP1, hP1, fun j hj h1 _ => hP.2.2.2.2 j hj h1⟩,
    ⟨hD.1, hD.2.1, hD.2.2.1, sub_val hD.2.2.2.1 h5.2.2.2.2.2.1 rfl (by decide),
      sub_val hD.2.2.2.2.1 h5.2.2.2.2.2.2.1 rfl (by decide), hD.2.2.2.2.2⟩,
    ⟨hMk.1, hMk.2.1, hMk.2.2.1, hMk1, hMk1, fun j hj h1 _ => hMk.2.2.2.2 j hj h1⟩,
    ⟨hV.1, hV.2.1, hV.2.2.1, hV1, hV1, fun j hj h1 _ => hV.2.2.2.2 j hj h1⟩⟩
private theorem s2_cslot {postB : SvmState} {k : Nat} (hk : k < 10) (key own : Pubkey)
    (hKey : (fMetasB[k]'hk).key = key) (hw : metaIsWritable fMetasB key = true)
    (pOld pNew : List BufPiece) {sz : Nat} {szU off1 off2 v1 v2 : UInt64} {a1 b1 a2 b2 : Nat}
    (hA : prChain1.accts key = some (wAcct key own (baOfPieces pOld)))
    (hRef : prRefChain3.accts key = some (wAcct key own (baOfPieces pNew)))
    (hSzN : (baOfPieces pNew).size = sz) (hSzO : (baOfPieces pOld).size = sz) (hSzU : szU = UInt64.ofNat sz)
    (ha1 : off1.toNat = a1) (hb1 : a1 + 8 = b1) (ha2 : off2.toNat = a2) (hb2 : a2 + 8 = b2)
    (hNW1 : off1.toNat + 8 < 2 ^ 64) (hNW2 : off2.toNat + 8 < 2 ^ 64) (hSzLt : sz < 2 ^ 64)
    (hDiff : ∀ j : Fin sz, ¬(off1.toNat ≤ j.val ∧ j.val < off1.toNat + 8) →
      ¬(off2.toNat ≤ j.val ∧ j.val < off2.toNat + 8) →
      byteArrayRead (baOfPieces pOld) j.val = byteArrayRead (baOfPieces pNew) j.val)
    (hW1 : ∀ d : Fin 8, u64Byte v1 d.val = byteArrayRead (baOfPieces pNew) (off1.toNat + d.val))
    (hW2 : ∀ d : Fin 8, u64Byte v2 d.val = byteArrayRead (baOfPieces pNew) (off2.toNat + d.val))
    (hS : S2Slot postB k sz szU off1 off2 v1 v2 a1 b1 a2 b2) :
    (commitTx prChain1 fMetasB fSgB postB).accts key = prRefChain3.accts key := by
  have hNd : ((txAccSpecs prChain1 fMetasB fSgB)[k]'(by
      rw [txAccSpecs_length]
      exact hk)).isDup = false := by
    have hAll : (prSpecsB.all fun x => !x.isDup) = true := by decide +kernel
    have hjP : k < prSpecsB.length := hk
    simp only [s2_specs]
    have hm := List.all_eq_true.mp hAll (prSpecsB[k]'hjP) (List.getElem_mem hjP)
    simp only [Bool.not_eq_true'] at hm
    exact hm
  have hEx : (prChain1.acctOrEmpty key).executable = false := by
    rw [Chain.acctOrEmpty, hA]
    rfl
  have hCW := commitTx_writable_at_slot prChain1 fMetasB fSgB postB hw hk hKey hNd
  rw [s2_specs, hEx] at hCW
  have hR := pr_slot_eq pr_bndB s2_mem hk hNd hKey pOld pNew hA hSzN hSzO hNW1 hNW2 hSzLt hDiff hW1 hW2
    (vB k) (congrArg (fun x => accPtr ACC_MEM_LO x k) s2_specs.symm)
    hS.1 hS.2.1 (hSzU ▸ hS.2.2.1) hS.2.2.2.1 hS.2.2.2.2.1
    (fun j hj hA1 hA2 => hS.2.2.2.2.2 j hj (hb1 ▸ ha1 ▸ hA1) (hb2 ▸ ha2 ▸ hA2))
  exact hCW.trans ((congrArg some hR).trans hRef.symm)
private theorem s2_c0 {postB}
    (h : S2Slot postB 0 168 168 InsPoolOff.totalShares InsPoolOff.totalShares 1900 1900 16 24 16 24) :
    (commitTx prChain1 fMetasB fSgB postB).accts fInsPool = prRefChain3.accts fInsPool :=
  s2_cslot (k := 0) (by decide) fInsPool fModProg rfl (by decide +kernel) (rPoolPieces 0 1 2000)
    (rPoolPieces 0 1 1900) (sz := 168) (szU := 168) (off1 := InsPoolOff.totalShares) (off2 := InsPoolOff.totalShares)
    (v1 := 1900) (v2 := 1900) (a1 := 16) (b1 := 24) (a2 := 16) (b2 := 24) (optAcctEqb_eq (by decide +kernel))
    (optAcctEqb_eq (by decide +kernel)) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) pr_diffs.1.1 pr_diffs.1.2 pr_diffs.1.2 h
private theorem s2_c3 {postB} (h : S2Slot postB 3 136 136 DexOff.totalInsurance DexOff.vaultBalance 3800 3800
    DexOff.totalInsurance.toNat (DexOff.totalInsurance.toNat + 8) DexOff.vaultBalance.toNat
    (DexOff.vaultBalance.toNat + 8)) :
    (commitTx prChain1 fMetasB fSgB postB).accts fDexKey = prRefChain3.accts fDexKey :=
  s2_cslot (k := 3) (by decide) fDexKey fCoreProg rfl (by decide +kernel) (rDexPieces 4000 0 4000)
    (rDexPieces 3800 0 3800) (sz := 136) (szU := 136) (off1 := DexOff.totalInsurance) (off2 := DexOff.vaultBalance)
    (v1 := 3800) (v2 := 3800) (a1 := DexOff.totalInsurance.toNat) (b1 := DexOff.totalInsurance.toNat + 8)
    (a2 := DexOff.vaultBalance.toNat) (b2 := DexOff.vaultBalance.toNat + 8) (optAcctEqb_eq (by decide +kernel))
    (optAcctEqb_eq (by decide +kernel)) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) pr_diffs.2.1.1 pr_diffs.2.1.2.1 pr_diffs.2.1.2.2 h
private theorem prMktA : prChain1.accts fMktKey = some (wAcct fMktKey fCoreProg (baOfPieces (prMktP 4000))) :=
  optAcctEqb_eq (by decide +kernel)
private theorem prMktR : prRefChain3.accts fMktKey = some (wAcct fMktKey fCoreProg (baOfPieces (prMktP 3800))) :=
  optAcctEqb_eq (by decide +kernel)
private theorem prMktS4 : (baOfPieces (prMktP 4000)).size = 464 := by decide +kernel
private theorem prMktS3 : (baOfPieces (prMktP 3800)).size = 464 := by decide +kernel
private theorem s2_c4 {postB} (h : S2Slot postB 4 464 464 MktOff.insurance MktOff.insurance 3800 3800
    MktOff.insurance.toNat (MktOff.insurance.toNat + 8) MktOff.insurance.toNat (MktOff.insurance.toNat + 8)) :
    (commitTx prChain1 fMetasB fSgB postB).accts fMktKey = prRefChain3.accts fMktKey :=
  s2_cslot (k := 4) (by decide) fMktKey fCoreProg rfl (by decide +kernel) (prMktP 4000) (prMktP 3800) (sz := 464)
    (szU := 464) (off1 := MktOff.insurance) (off2 := MktOff.insurance) (v1 := 3800) (v2 := 3800)
    (a1 := MktOff.insurance.toNat) (b1 := MktOff.insurance.toNat + 8) (a2 := MktOff.insurance.toNat)
    (b2 := MktOff.insurance.toNat + 8) prMktA prMktR prMktS3 prMktS4 rfl rfl rfl rfl rfl (by decide) (by decide)
    (by decide) pr_diffs.2.2.1.1 pr_diffs.2.2.1.2 pr_diffs.2.2.1.2 h
private theorem s2_c7 {postB}
    (h : S2Slot postB 7 165 165 SPL_TOKEN_AMOUNT_OFF SPL_TOKEN_AMOUNT_OFF 3800 3800 64 72 64 72) :
    (commitTx prChain1 fMetasB fSgB postB).accts fVaultKey = prRefChain3.accts fVaultKey :=
  s2_cslot (k := 7) (by decide) fVaultKey splTokenProgId rfl (by decide +kernel) (rTokPieces fVaultKey 4000)
    (rTokPieces fVaultKey 3800) (sz := 165) (szU := 165) (off1 := SPL_TOKEN_AMOUNT_OFF) (off2 := SPL_TOKEN_AMOUNT_OFF)
    (v1 := 3800) (v2 := 3800) (a1 := 64) (b1 := 72) (a2 := 64) (b2 := 72) (optAcctEqb_eq (by decide +kernel))
    (optAcctEqb_eq (by decide +kernel)) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) pr_diffs.2.2.2.1 pr_diffs.2.2.2.2 pr_diffs.2.2.2.2 h
private theorem s2_commit_eq :
    ∃ postB, InsuranceModule.dispatch ACC_MEM_LO s2Fast = .ok () postB ∧
      let c2 := commitTx prChain1 fMetasB fSgB postB
      c2.accts fInsPool = prRefChain3.accts fInsPool ∧ c2.accts fDexKey = prRefChain3.accts fDexKey ∧
      c2.accts fMktKey = prRefChain3.accts fMktKey ∧ c2.accts fVaultKey = prRefChain3.accts fVaultKey := by
  obtain ⟨postB, hDispB, hP, hD, hMk, hV⟩ := s2_exec
  exact ⟨postB, hDispB, s2_c0 hP, s2_c3 hD, s2_c4 hMk, s2_c7 hV⟩

theorem lpB_trace :
    ∃ snap2 snap3 : Snapshot prTrack,
      CompiledInsBufQueueTrace prTrack fRecA fBufPool prSnap1 [(prSnap1, snap2), (snap2, snap3)] snap3 ∧
      snap3.chain.slot = 5700 ∧ snap3.nav = prNav 3800 1900 ∧
      txAccSpecs snap3.chain fMetasW fSgW = txAccSpecs prRefChain3 fMetasW fSgW ∧
      serializeLinkedInsTx snap3.chain fMetasW fSgW fIxW fModProg fCoreProg =
        serializeLinkedInsTx prRefChain3 fMetasW fSgW fIxW fModProg fCoreProg ∧
      (AgaveTxBounds prRefChain3 fMetasW fSgW fIxW → AgaveTxBounds snap3.chain fMetasW fSgW fIxW) ∧
      byteArrayReadU64 (prSnap1.chain.acctOrEmpty fInsPool).data InsPoolOff.totalShares.toNat = 2000 ∧
      byteArrayReadU64 (snap3.chain.acctOrEmpty fInsPool).data InsPoolOff.totalShares.toNat = 1900 ∧
      (Market.readBytes (snap3.chain.acctOrEmpty fMktKey).data).insurance = 3800 := by
  obtain ⟨postB, hDispB, hS0, hS3, hS4, hS7⟩ := s2_commit_eq
  let c2 := commitTx prChain1 fMetasB fSgB postB
  let c3 := { c2 with slot := 5700 }
  have hBufEq : c2.accts fBufPool = some (mkAcct fBufPool fModProg 10000000 (baOfPieces (rPoolPieces 1 254 2000))) :=
    (commitTx_readOnly_eq prChain1 fMetasB fSgB postB (by decide +kernel)).trans (optAcctEqb_eq (by decide +kernel))
  have hS4' : c2.accts fMktKey = some (mkAcct fMktKey fCoreProg 10000000 (baOfPieces (prMktP 3800))) :=
    hS4.trans (optAcctEqb_eq (by decide +kernel))
  have hS0' : c2.accts fInsPool =
      some (mkAcct fInsPool fModProg 10000000 (baOfPieces (rPoolPieces 0 1 1900))) :=
    hS0.trans (optAcctEqb_eq (by decide +kernel))
  let snap2 : Snapshot prTrack := ⟨c2, prNav 3800 1900, pr_bound hS4' hS0' hBufEq (Or.inr rfl) (Or.inr rfl)⟩
  let snap3 : Snapshot prTrack := ⟨c3, prNav 3800 1900, pr_bound (c := c3) hS4' hS0' hBufEq (Or.inr rfl) (Or.inr rfl)⟩
  have hAgreeW := serializeTx_agree_eq (c1 := c3) (c2 := prRefChain3) (metas := fMetasW) (sg := fSgW)
      (ix := fIxW) (progId := fModProg) (fun m hm => by
    have hM := List.all_eq_true.mp (by decide +kernel : (fMetasW.all fun m =>
      decide (m.key = fInsPool ∨ m.key = fDexKey ∨ m.key = fMktKey ∨ m.key = fVaultKey) ||
      (!metaIsWritable fMetasB m.key && optAcctEqb (prChain1.accts m.key) (prRefChain3.accts m.key))) = true) m hm
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hM
    rcases hM with (hk | hk | hk | hk) | ⟨hRO, hEq⟩
    · exact hk ▸ hS0
    · exact hk ▸ hS3
    · exact hk ▸ hS4
    · exact hk ▸ hS7
    · exact (commitTx_readOnly_eq prChain1 fMetasB fSgB postB hRO).trans (optAcctEqb_eq hEq)) rfl rfl rfl rfl rfl rfl
  have hDispCore : InsuranceModule.dispatch ACC_MEM_LO
      (TypedAuthenticCoreReplayPrims.serializeLinkedCoreTx concreteTypedWorld.progId prSnap1.chain
        fMetasB fSgB fIxB prTrack.moduleId fAuthCpi) = .ok () postB :=
    (congrArg (InsuranceModule.dispatch ACC_MEM_LO) s2_fast).trans hDispB
  let hExec : LinkedInsWithdrawExec prTrack prSnap1 snap2 := ⟨fMetasB, fSgB, fIxB, fAuthCpi, postB,
    ⟨by decide, by decide, by decide, by decide,
      by unfold TypedWorld.isOffCurve ConcreteIsOffCurvePda
         decide +kernel,
      show fInsPool ≠ concreteTypedWorld.vaultKey by decide, by decide,
      by unfold TypedWorld.isOffCurve ConcreteIsOffCurvePda
         decide +kernel,
      show fBufPool ≠ concreteTypedWorld.vaultKey by decide, by decide, fun b => ⟨b, rfl⟩⟩,
    prChain1_inv, by decide +kernel, pr_bndB, rfl, by decide, by decide, rfl, fun p hp => by
      cases Option.some.inj (hp.symm.trans (optAcctEqb_eq (by decide +kernel) :
        prSnap1.chain.accts prTrack.insPool = some (wAcct fInsPool fModProg (baOfPieces (rPoolPieces 0 1 2000)))))
      decide +kernel,
    hDispCore, rfl⟩
  have hProtStep : BothProtRO fMetasB fRecA fBufPool := fun m hm hw => by
    have hM := List.all_eq_true.mp (by decide +kernel :
      fMetasB.all (fun x => !x.isWritable || ((x.key != fRecA) && (x.key != fBufPool))) = true) m hm
    simp only [hw, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne] at hM
    exact hM
  refine ⟨snap2, snap3, .snoc (.snoc (.refl _) (.insLiquidityLinked hExec ⟨rfl, rfl, rfl⟩ hProtStep))
    (.slotTick (show (2900 : UInt64) ≤ 5700 by decide) rfl ⟨rfl, rfl, rfl⟩), rfl, rfl,
    hAgreeW.1, hAgreeW.2.2.2.2 fCoreProg, hAgreeW.2.2.1, by decide +kernel, ?_, ?_⟩
  · change byteArrayReadU64 (c2.acctOrEmpty fInsPool).data InsPoolOff.totalShares.toNat = 1900
    rw [Chain.acctOrEmpty, hS0]
    decide +kernel
  · change (Market.readBytes (c2.acctOrEmpty fMktKey).data).insurance = 3800
    rw [Chain.acctOrEmpty, hS4]
    decide +kernel

end Percolator.Verify.AbstractInsPostResolveWitnessSteps

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsPostResolveWitnessSteps."
