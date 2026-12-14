import Percolator.Verify.TypedVaultQueueNiDepExec
import Percolator.Verify.TypedVaultQueueNiDepLink
import Percolator.Verify.TypedVaultQueueNiDepositCommit
import LeanSVM.Verify.Hygiene

/-! # Concrete Op 2 (`DepositVault`) `VaultDepositCommitSpec` Discharge -/

namespace Percolator.Verify.TypedVaultQueueNiDepSpec

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.TxForward LeanSVM.Verify.CpiInvokeAuto
open Percolator PercolatorVault TypedVaultDepositNoDilution TypedVaultDepositNavPost
  TypedVaultWithdrawExists TypedVaultWithdrawFull TypedVaultQueueNiReadback
  TypedVaultQueueNiDepositCommit TypedVaultQueueNiFixture TypedVaultQueueNiDepPre
  TypedVaultQueueNiDepApply TypedVaultQueueNiDepTab TypedVaultQueueNiDepLink
  TypedVaultQueueNiDepExec

private theorem dep_leg_active_zero (j : Nat) (hj : j < 8) :
    vDepS0.readU8 (AccountView.dataPtr (depPtr 5) + PflOff.headerSize +
      UInt64.ofNat j * PflOff.legStride + LegOff.active) = 0 := by
  have h1 (k : Nat) (hk : k < 8) :
      PflOff.headerSize + (UInt64.ofNat k * PflOff.legStride + LegOff.active) =
        UInt64.ofNat (144 + k * 104) := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  rw [u64_add_assoc, u64_add_assoc, h1 j hj]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact (depU8 ⟨5, by decide⟩ _ (by decide +kernel)).trans (by decide +kernel)

private theorem dep_posPnl_zero (idx : Nat) :
    posPnlFrom (AccountView.dataPtr (depPtr 5)) vDepS0 idx = 0 := by
  by_cases h : idx < 8
  · rw [posPnlFrom_lt8 _ _ h, dep_leg_active_zero idx h]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact dep_posPnl_zero (idx + 1)
  · exact posPnlFrom_ge8 _ _ (by omega)
termination_by 8 - idx

private theorem dep_navScan :
    NavScanInputs vDepS0 (AccountView.dataPtr (depPtr 0)) (depPtr 5) (depPtr 9) [] 10 := by
  refine ⟨?_, ?_, ?_, ?_, ⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩,
    fun _ h => absurd h (List.not_mem_nil), fun _ h => absurd h (List.not_mem_nil), by decide,
    fun _ h => absurd h (List.not_mem_nil), ?_, dep_posPnl_zero 0⟩
  · rw [(depSlotInfo ⟨5, by decide⟩).2.2.2.1,
        show readPubkey vDepS0 ((depPtr 0).dataPtr + PvOff.vaultPortfolio) =
          byteArrayReadPubkey (vChain0.acctOrEmpty (vDepMetas[0]'(by decide)).key).data 72 from
          depPub ⟨0, by decide⟩ 72 (by decide +kernel)]
    decide +kernel
  · rw [(depSlotInfo ⟨5, by decide⟩).2.2.2.2.1, (depSlotInfo ⟨9, by decide⟩).2.2.2.1]
    decide +kernel
  · exact (depSlotInfo ⟨5, by decide⟩).2.2.2.2.2.2.trans (by decide +kernel)
  · change vDepS0.readU32 ((depPtr 5).dataPtr + UInt64.ofNat 0) = MAGIC_PORTFOLIO
    exact (depU32 ⟨5, by decide⟩ 0 (by decide +kernel)).trans (by decide +kernel)
  · intro j hj hAct
    have hZ := dep_leg_active_zero j.toNat hj
    rw [UInt64.ofNat_toNat] at hZ
    exact absurd hZ hAct

private theorem dep_readLayout :
    DepositReadLayout vDepS0 (depPtr 0) (depPtr 1) (depPtr 5) :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩,
   ⟨by decide +kernel, by decide +kernel⟩, Or.inr (by decide +kernel), Or.inl (by decide +kernel),
   Or.inl (by decide +kernel), by decide +kernel, by decide +kernel, by decide⟩

private theorem dep_not_cpiFoot {sPost : SvmState} (hFr : MemStackOr vDepS0 sPost depFoot)
    {p : Ptr} {w : UInt64} {x : Ptr} (hx : inSpan p w x)
    (hDisj : ∀ a ∈ depViews,
      p.toNat + w.toNat ≤ a.toNat ∨
      a.dataPtr.toNat + (vDepS0.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ p.toNat) :
    ¬ CpiCommitted.CpiFoot sPost depViews x := by
  rintro ⟨a, ha, hLo, hHi⟩
  have hLenK (k : Fin 10) (hk : 2 ≤ k.1) :
      sPost.readU64 (depPtr k.1 + ABI.accDataLenOffset) = vDepS0.readU64 (depPtr k.1 + ABI.accDataLenOffset) :=
    (depTab_dataLen hFr k hk).trans (depSlotInfo k).2.2.2.2.2.2.symm
  have hLenEq : sPost.readU64 (a + ABI.accDataLenOffset) = vDepS0.readU64 (a + ABI.accDataLenOffset) := by
    simp only [depViews, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hLenK ⟨4, by decide⟩ (by decide)
    · exact hLenK ⟨5, by decide⟩ (by decide)
    · exact hLenK ⟨2, by decide⟩ (by decide)
    · exact hLenK ⟨3, by decide⟩ (by decide)
    · exact hLenK ⟨6, by decide⟩ (by decide)
    · exact hLenK ⟨7, by decide⟩ (by decide)
    · exact hLenK ⟨8, by decide⟩ (by decide)
  rw [hLenEq] at hHi
  have hD := hDisj a ha
  unfold inSpan at hx
  omega

private theorem dep_supplyLayout {sPost : SvmState} (hFr : MemStackOr vDepS0 sPost depFoot)
    (hRm : StackRoom sPost 1264) (hNz : (1264 : UInt64) < sPost.stackSp) :
    DepositSupplyLayout sPost (AccountView.dataPtr (depPtr 0)) depViews := by
  refine ⟨hRm, hNz, depMems, ⟨by decide +kernel, by decide +kernel⟩,
    fun a ha => (depLens hFr a ha).1, fun x hx => dep_not_cpiFoot hFr hx fun a ha => ?_⟩
  simp only [depViews, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact Or.inl (by decide +kernel)

private theorem dep_navGeom {T : DepositPricingTrace ACC_MEM_LO vDepS0} {sPost : SvmState}
    (hV : T.vault = depPtr 0) (hR : T.receipt = depPtr 1) (hD : T.depositor = depPtr 2)
    (hTok : T.token = depPtr 3) (hDx : T.dex = depPtr 4) (hPf : T.pfl = depPtr 5)
    (hMn : T.mint = depPtr 6) (hDv : T.dexVault = depPtr 7) (hTp : T.tokProg = depPtr 8)
    (hPc : T.perc = depPtr 9) (hFr : MemStackOr vDepS0 sPost depFoot) :
    DepositNavGeometry T sPost [] := by
  have hSpanDisj {p1 len1 p2 len2 x : Ptr}
      (h : p1.toNat + len1.toNat ≤ p2.toNat ∨ p2.toNat + len2.toNat ≤ p1.toNat)
      (h1 : inSpan p1 len1 x) (h2 : inSpan p2 len2 x) : False := by
    unfold inSpan at h1 h2
    omega
  refine ⟨by rw [hPf]
             exact ⟨by decide +kernel, by decide +kernel⟩,
          by rw [hV]
             exact ⟨by decide +kernel, by decide +kernel⟩, ?_, ?_, ?_⟩
  · intro x hx
    unfold NavExternalByte at hx
    rw [hPf, hV, hPc] at hx
    rw [hR]
    rcases hx with hP | hH | hVP | hPK | ⟨_, hm, _⟩
    · exact hSpanDisj (Or.inr (by decide +kernel)) hP
    · exact hSpanDisj (Or.inr (by decide +kernel)) hH
    · exact hSpanDisj (Or.inl (by decide +kernel)) hVP
    · exact hSpanDisj (Or.inr (by decide +kernel)) hPK
    · exact absurd hm (List.not_mem_nil)
  · intro x hx
    unfold NavExternalByte at hx
    rw [hPf, hV, hPc] at hx
    rw [hV]
    rintro (hS | hDep)
    · rcases hx with hP | hH | hVP | hPK | ⟨_, hm, _⟩
      · exact hSpanDisj (Or.inr (by decide +kernel)) hP hS
      · exact hSpanDisj (Or.inr (by decide +kernel)) hH hS
      · exact hSpanDisj (Or.inl (by decide +kernel)) hVP hS
      · exact hSpanDisj (Or.inr (by decide +kernel)) hPK hS
      · exact absurd hm (List.not_mem_nil)
    · rcases hx with hP | hH | hVP | hPK | ⟨_, hm, _⟩
      · exact hSpanDisj (Or.inr (by decide +kernel)) hP hDep
      · exact hSpanDisj (Or.inr (by decide +kernel)) hH hDep
      · exact hSpanDisj (Or.inl (by decide +kernel)) hVP hDep
      · exact hSpanDisj (Or.inr (by decide +kernel)) hPK hDep
      · exact absurd hm (List.not_mem_nil)
  · intro x hx
    unfold NavExternalByte at hx
    rw [hV, hPc] at hx
    rw [hDx, hPf, hD, hTok, hMn, hDv, hTp]
    rcases hx with hVP | hPK | ⟨_, hm, _⟩
    · exact dep_not_cpiFoot hFr hVP fun a ha => by
        simp only [depViews, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals exact Or.inl (by decide +kernel)
    · exact dep_not_cpiFoot hFr hPK fun a ha => by
        simp only [depViews, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [(depSlotInfo ⟨4, by decide⟩).2.2.2.2.2.2]
          exact Or.inr (by decide +kernel)
        · rw [(depSlotInfo ⟨5, by decide⟩).2.2.2.2.2.2]
          exact Or.inr (by decide +kernel)
        · rw [(depSlotInfo ⟨2, by decide⟩).2.2.2.2.2.2]
          exact Or.inr (by decide +kernel)
        · rw [(depSlotInfo ⟨3, by decide⟩).2.2.2.2.2.2]
          exact Or.inr (by decide +kernel)
        · rw [(depSlotInfo ⟨6, by decide⟩).2.2.2.2.2.2]
          exact Or.inr (by decide +kernel)
        · rw [(depSlotInfo ⟨7, by decide⟩).2.2.2.2.2.2]
          exact Or.inr (by decide +kernel)
        · rw [(depSlotInfo ⟨8, by decide⟩).2.2.2.2.2.2]
          exact Or.inr (by decide +kernel)
    · exact absurd hm (List.not_mem_nil)

private def depB : TxSlotBundle vChain0 vDepMetas [vOtherOwn] vDepIx vVaultProg 10 where
  hB := vBoundsDep
  hLen := by decide
  hNonDup := fun i _ => by
    have hAll : (txAccSpecs vChain0 vDepMetas [vOtherOwn]).all (fun s => !s.isDup) = true := by
      decide +kernel
    have hi : i.val < (txAccSpecs vChain0 vDepMetas [vOtherOwn]).length := by
      rw [txAccSpecs_length]
      exact i.isLt
    have hM := List.all_eq_true.mp hAll _ (List.getElem_mem hi)
    simpa only [Bool.not_eq_true'] using hM

/-- Complete `VaultDepositCommitSpec` discharge for concrete linked-CPI Op 2 witness `vDepS0`. -/
theorem vDepSpec :
    ∀ post, PercolatorVault.dispatch ACC_MEM_LO vDepS0 = .ok () post →
      VaultDepositCommitSpec vVaultProg vPercProg vVaultKey vPflKey vChain0
        vDepMetas [vOtherOwn] vDepIx vDepCpi post := by
  intro post hRun
  obtain ⟨postDep, hOk, hPostRm⟩ := vDepDispatch_ok
  have hPostEq : post = postDep := (SvmStep.ok.inj (hRun.symm.trans hOk)).2
  subst hPostEq
  obtain ⟨T, hV, hR, hD, hTok, hDx, hPf, hMn, hDv, hTp, hPc, hIx, hNm, hSl, hNav, hSpAl, hFrAl, hPAl⟩ :=
    depPricingTrace
  have hAlRoom : StackRoom T.aligned 8 := by
    rw [StackRoom, hSpAl]
    decide
  obtain ⟨q, sPre, hMul, hQNat, _, hStepMul, hMulMem, _⟩ :=
    mulDiv64_succeeds_full 1000 1502 1000 T.aligned (by decide) (by decide) hAlRoom
  have hQ : q = 1502 := UInt64.toNat_inj.mp (hQNat.trans (by decide))
  subst hQ
  have hFrPre : MemStackOr vDepS0 sPre (fun _ => False) :=
    hFrAl.trans_same (fun x hx => hMulMem x (fun hLo => hx (Or.inl hLo)))
  have hPMul : Plain T.aligned sPre := (PlainM.mulDiv 1000 1502 1000 T.aligned 1502 sPre hAlRoom.1 hMul).1
  obtain ⟨sPost, hAppRun, hFrApp, hPApp, hSpApp, _⟩ := apply_dep_run hFrPre
  have hFrPost : MemStackOr vDepS0 sPost depFoot := (fr_mono hFrPre (fun _ h => h.elim)).trans_same hFrApp
  have hPPost : Plain vDepS0 sPost := hPAl.trans (hPMul.trans hPApp)
  have hSpPre : sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat - 72 ≤ sPre.stackSp.toNat := by
    have h1 := hStepMul.1
    have h2 := hStepMul.2
    rw [hSpAl] at h1 h2
    have : (STACK_MEM_HI - 64).toNat = STACK_MEM_HI.toNat - 64 := by decide
    omega
  have h2k : 2000 ≤ STACK_MEM_HI.toNat := by decide
  have hRmPost : StackRoom sPost 1264 := by
    rw [StackRoom, hSpApp]
    omega
  have hNzPost : (1264 : UInt64) < sPost.stackSp := UInt64.lt_iff_toNat_lt.mpr (by
    rw [hSpApp]
    change 1264 < sPre.stackSp.toNat
    omega)
  have hTot0 : vDepS0.readU64 (AccountView.dataPtr (depPtr 0) + PvOff.totalShares) = 1502 :=
    (depU64 ⟨0, by decide⟩ 152 (by decide +kernel)).trans (by decide +kernel)
  have hTotAl : T.aligned.readU64 (AccountView.dataPtr (depPtr 0) + PvOff.totalShares) = 1502 := by
    rw [readU64_outside_writes hFrAl ⟨by decide +kernel, by decide +kernel⟩ (fun _ _ h => h)]
    exact hTot0
  have hRecMag : vDepS0.readU32 (AccountView.dataPtr (depPtr 1) + PvRecOff.magic) = MAGIC_PVREC :=
    (depU32 ⟨1, by decide⟩ 0 (by decide +kernel)).trans (by decide +kernel)
  have hAmt : vDepS0.readU64 (T.ix.ptr + 1) = 1000 := by
    rw [hIx]
    exact depIxAmt
  have hNavEq : vaultNavNat vDepS0 (depPtr 5) = 1000 := by
    unfold vaultNavNat
    have hC : vDepS0.readU64 ((depPtr 5).dataPtr + PflOff.capital) = 1000 :=
      (depU64 ⟨5, by decide⟩ 88 (by decide +kernel)).trans (by decide +kernel)
    have hM : vDepS0.readU64 ((depPtr 5).dataPtr + PflOff.totalLockedMm) = 0 :=
      (depU64 ⟨5, by decide⟩ 16 (by decide +kernel)).trans (by decide +kernel)
    rw [hC, hM]
    decide
  have hS0 : serializeTxWithLinkedCpi vChain0 vDepMetas [vOtherOwn] vDepIx vVaultProg vDepCpi
      [pubkeyToBytes vPercProg] = vDepS0 := rfl
  unfold VaultDepositCommitSpec
  dsimp only
  rw [hS0]
  refine ⟨depB, T, sPre, sPost, 1502, [], fun _ => rfl,
    by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩,
    by rw [hIx]
       exact depIxOp, by rw [hV, hR, hPf]
                         exact dep_readLayout,
    by rw [hNm]
       decide, hAlRoom.1, by rw [hV, hTotAl]
                             decide,
    by rw [hAmt, hV, hTotAl, hNav]
       exact hMul,
    by rw [hR, hV, hRecMag, hSl, hAmt, hTot0]
       exact hAppRun,
    by rw [hV, hDx, hPf, hD, hTok, hMn, hDv, hTp]
       exact dep_supplyLayout hFrPost hRmPost hNzPost, ?_,
    dep_navGeom hV hR hD hTok hDx hPf hMn hDv hTp hPc hFrPost,
    by rw [hV, hPf, hPc, hSl]
       exact dep_navScan, ⟨by decide, Nat.le_refl _⟩, hPostRm, trivial,
    by rw [hNav, hPf, hNavEq]
       rfl, by rw [hNav, hAmt]
               decide⟩
  intro table u hFrT hStT hTlT hCfg1 hCfg2 hBytes wire hPriv
  rw [hDx, hPf, hD, hTok, hMn, hDv, hTp] at hBytes wire hPriv ⊢
  rw [hPc] at wire ⊢
  rw [hAmt] at hBytes ⊢
  obtain ⟨mP, spP, hPEq⟩ := hPPost
  have hK9 : accKey sPost (depPtr 9) = vPercProg :=
    (depTab_key hFrPost ⟨9, by decide⟩ (by decide)).trans (by decide +kernel)
  exact deposit_linked_callback hRmPost hFrT hStT hTlT hCfg1 hCfg2
    (by rw [hK9, hPEq]
        rfl)
    (by rw [hK9, hPEq]
        rfl)
    depWins depMems ⟨by decide +kernel, by decide +kernel⟩ (depLens hFrPost) (depSlotsDisj hFrPost)
    (depNodup hFrPost)
    ((depTab_dataLen hFrPost ⟨4, by decide⟩ (by decide)).trans (by decide +kernel))
    ((depTab_dataLen hFrPost ⟨5, by decide⟩ (by decide)).trans (by decide +kernel))
    ((depTab_dataLen hFrPost ⟨3, by decide⟩ (by decide)).trans (by decide +kernel))
    ((depTab_dataLen hFrPost ⟨6, by decide⟩ (by decide)).trans (by decide +kernel))
    ((depTab_dataLen hFrPost ⟨7, by decide⟩ (by decide)).trans (by decide +kernel))
    ((depTab_owner hFrPost ⟨5, by decide⟩ (by decide)).trans
      ((show (depSpec ⟨5, by decide⟩).owner = (depSpec ⟨9, by decide⟩).key from by decide +kernel).trans
        (depTab_key hFrPost ⟨9, by decide⟩ (by decide)).symm))
    ((depTab_key hFrPost ⟨8, by decide⟩ (by decide)).trans (by decide +kernel))
    hBytes wire hPriv

end Percolator.Verify.TypedVaultQueueNiDepSpec

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiDepSpec."
