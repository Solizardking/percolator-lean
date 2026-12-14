import Percolator.Verify.TypedVaultLpPosPnlContract
import Percolator.Verify.TypedVaultLpWdAuthGate
import LeanSVM.Verify.Hygiene
/-!
Closed, non-vacuous compiled witness for atomic linked-CPI positive-payout
`VaultLpStep.vaultWithdrawCpi` (`payout = 200000 > 0`) on a portfolio with STRICTLY POSITIVE
unrealized PnL (`posPnl = 200000 > 0`, `navDep = 1200000 > VaultRealizedEquity`), proving exact
pro-rata payout against `totCap` with ZERO `deferredCoreCpiHandler` and ZERO `hCapLe` (Issue #150).
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedVaultLpPosPnlWitness
open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.MathSpecs Percolator Percolator.PercolatorVault Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpReceiptNi
open Percolator.Verify.TypedVaultLpWithdrawPre Percolator.Verify.TypedVaultLpWithdrawPreProof
open Percolator.Verify.TypedVaultLpStep Percolator.Verify.TypedVaultLpWitnessFixture
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedVaultWithdrawFinal Percolator.Verify.TypedVaultLpFlatWdBridge
open Percolator.Verify.TypedVaultLpPosPnlFixture Percolator.Verify.TypedVaultLpPosPnlBridge
open Percolator.Verify.TypedVaultLpPosPnlContract
private theorem wdrPosPv_nonDup_all :
    (txAccSpecs sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners).all (fun s => !s.isDup) = true := by
  decide +kernel
private theorem wdrPos_pre_check :
    (match pvWithdrawPreCpi ACC_MEM_LO wdrPosPre0 with
     | .ok (_, p, _, nm) u =>
       (p == 200000) && (nm == 0) && decide (1300 ≤ u.stackSp.toNat) &&
       (u.callerProgramId == wdrPosPre0.callerProgramId) && u.cpiBaselineMem.isNone &&
       (u.txDataAllocated == 0) &&
       (u.callerSlotPrivileges 0 == wdrPosPre0.callerSlotPrivileges 0) &&
       ((Seven sampleWdrAccs).all fun x =>
         (u.callerSlotPrivileges x.keyPtr == wdrPosPre0.callerSlotPrivileges x.keyPtr) &&
         (u.callerSlotPrivileges (x + ABI.accLamportsOffset) ==
           wdrPosPre0.callerSlotPrivileges (x + ABI.accLamportsOffset))) &&
       (u.linkedCalleeProgs == wdrPosPre0.linkedCalleeProgs) &&
       (u.readU8 (AccountView.dataPtr sampleWdrAccs.vault + PvOff.pdaBump) ==
         wdrPosPre0.readU8 (AccountView.dataPtr sampleWdrAccs.vault + PvOff.pdaBump))
     | .err _ _ => false) = true := by
  decide +kernel
private theorem wdrPos_pre0_cpi_facts :
    (∀ x ∈ Hdrs sampleWdrAccs, inAccMem x 88) ∧
    inAccMem (AccountView.dataPtr sampleWdrAccs.vault) PvOff.size.toNat ∧
    (∀ x ∈ Seven sampleWdrAccs, CallerAccount wdrPosPre0 x) ∧
    CpiMemH sampleWdrAccs (wdrPosPre0.readU8 (AccountView.dataPtr sampleWdrAccs.vault + PvOff.pdaBump))
      wdrPosPre0 ∧
    wdrPosPre0.callerProgramId.length = 32 ∧
    (accPtr ACC_MEM_LO (txAccSpecs sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners) 0 = sampleWdrAccs.vault ∧
     accPtr ACC_MEM_LO (txAccSpecs sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners) 1 = sampleWdrAccs.receipt ∧
     accPtr ACC_MEM_LO (txAccSpecs sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners) 2 = sampleWdrAccs.owner ∧
     accPtr ACC_MEM_LO (txAccSpecs sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners) 3 = sampleWdrAccs.destTok ∧
     accPtr ACC_MEM_LO (txAccSpecs sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners) 4 = sampleWdrAccs.dex ∧
     accPtr ACC_MEM_LO (txAccSpecs sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners) 5 = sampleWdrAccs.vaultPfl ∧
     accPtr ACC_MEM_LO (txAccSpecs sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners) 6 = sampleWdrAccs.vaultAuthPda ∧
     accPtr ACC_MEM_LO (txAccSpecs sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners) 7 = sampleWdrAccs.mint ∧
     accPtr ACC_MEM_LO (txAccSpecs sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners) 8 = sampleWdrAccs.dexVault ∧
     accPtr ACC_MEM_LO (txAccSpecs sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners) 9 = sampleWdrAccs.tokProg ∧
     accPtr ACC_MEM_LO (txAccSpecs sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners) 10 = sampleWdrAccs.percProg) := by
  refine ⟨by
      simp only [Hdrs, Seven, List.cons_append, List.nil_append, List.forall_mem_cons, List.mem_nil_iff,
        false_implies, implies_true, and_true]
      decide,
    by decide,
    by
      simp only [Seven, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      decide +kernel,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      ⟨by
          simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
          decide +kernel,
       by
          simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
          decide +kernel,
       by decide +kernel, by decide +kernel, by decide +kernel⟩⟩,
    by decide +kernel, by decide +kernel⟩
private theorem wdrPosPv_run_ok :
    ∃ a mk u t,
      pvWithdrawPreCpi ACC_MEM_LO wdrPosPre0 = .ok (a, (200000 : UInt64), mk, 0) u ∧
      1265 ≤ u.stackSp.toNat ∧
      hwCpi a 200000 mk 0 u = .ok () t := by
  cases hPre : pvWithdrawPreCpi ACC_MEM_LO wdrPosPre0 with
  | err _ _ =>
    have hC := wdrPos_pre_check
    rw [hPre] at hC
    cases hC
  | ok r uB2 =>
    rcases r with ⟨a, pay, mk, nm⟩
    have hC := wdrPos_pre_check
    rw [hPre] at hC
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isNone_iff_eq_none] at hC
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hSp1300⟩, hCallerId⟩, hNoBase⟩, hTxAlloc⟩, hPriv0⟩, hPrivAll⟩, hLinkEq⟩, hBumpEq⟩ := hC
    have hPrivEq : ∀ x ∈ Seven sampleWdrAccs,
        uB2.callerSlotPrivileges x.keyPtr = wdrPosPre0.callerSlotPrivileges x.keyPtr ∧
        uB2.callerSlotPrivileges (x + ABI.accLamportsOffset) =
          wdrPosPre0.callerSlotPrivileges (x + ABI.accLamportsOffset) := fun x hx => by
      have h := List.all_eq_true.mp hPrivAll x hx
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨h.1, h.2⟩
    obtain ⟨b, _, _, _, ev, er, eo, ed, edx, epfl, eauth, em, edv, etp, eperc, _, _, _, _, _, _,
      hB2B3, hHdr0, _, hSpHi2, hU2Cpi⟩ := pvWithdrawPreCpi_bounds_linked wdrPosPv_bounds hPre
    obtain ⟨hHdrMem, hVM, hCaller0, hCpiH0, hCallerLen0,
      p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := wdrPos_pre0_cpi_facts
    have haEq : a = sampleWdrAccs := by
      cases a
      rcases (⟨ev.trans p0, er.trans p1, eo.trans p2, ed.trans p3, edx.trans p4, epfl.trans p5,
        eauth.trans p6, em.trans p7, edv.trans p8, etp.trans p9, eperc.trans p10⟩ :
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) with
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl
    subst haEq
    have hU2Mem : ∀ x, sampleWdrAccs.destTok.toNat ≤ x.toNat → uB2.mem x = wdrPosPre0.mem x := fun x hx =>
      hB2B3 x (by
        rintro (hSt | hBel)
        · have : STACK_MEM_HI.toNat ≤ sampleWdrAccs.destTok.toNat := by decide
          omega
        · have hD : b.slotPtr 3 = sampleWdrAccs.destTok := p3
          change x.toNat < (b.slotPtr 3).toNat at hBel
          rw [hD] at hBel
          omega)
    have hCaller2 : ∀ x ∈ Seven sampleWdrAccs, CallerAccount uB2 x := fun x hx => by
      obtain ⟨h1, h2, h3⟩ := hCaller0 x hx
      refine ⟨h1, h2, ?_⟩
      rw [hPriv0, (hPrivEq x hx).2]
      exact h3
    have hMemHdr : ∀ x ∈ Hdrs sampleWdrAccs, ∀ off : UInt64, off.toNat < 88 →
        uB2.mem (x + off) = wdrPosPre0.mem (x + off) := fun x hx off hOff => by
      simp only [Hdrs, List.mem_append] at hx
      rcases hx with h7 | hVP
      · obtain ⟨hGe, hNW, _⟩ := wdrPos_seven_ge x (List.mem_cons_of_mem _ h7)
        have hA := u64_add_toNat_noWrap (a := x) (b := off) (by omega)
        exact hU2Mem _ (by omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hVP
        rcases hVP with rfl | rfl
        · exact (hHdr0 (sampleWdrAccs.vault + off) (by
            have hV : b.slotPtr 0 = sampleWdrAccs.vault := p0
            rw [hV]
            have hVNW : sampleWdrAccs.vault.toNat + 92 < 2 ^ 64 := by decide
            have hA : (sampleWdrAccs.vault + off).toNat = sampleWdrAccs.vault.toNat + off.toNat :=
              u64_add_toNat_noWrap (by omega)
            have h92 : (92 : UInt64).toNat = 92 := rfl
            exact ⟨by omega, by omega⟩)).symm
        · obtain ⟨hGe, hNW, _⟩ := wdrPos_seven_ge sampleWdrAccs.percProg (List.mem_cons_self ..)
          have hA := u64_add_toNat_noWrap (a := sampleWdrAccs.percProg) (b := off) (by omega)
          exact hU2Mem _ (by omega)
    have hKey2 : ∀ x ∈ Hdrs sampleWdrAccs, accKey uB2 x = accKey wdrPosPre0 x := fun x hx => by
      have hM := hHdrMem x hx
      have hM2 := hM.2
      have h8 : (ABI.accKeyOffset : UInt64).toNat = 8 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have hA : (x + ABI.accKeyOffset).toNat = x.toNat + 8 := u64_add_toNat_noWrap (by omega)
      have hKeyNW : (AccountView.keyPtr x).toNat + 32 ≤ 2 ^ 64 := by
        change (x + ABI.accKeyOffset).toNat + 32 ≤ 2 ^ 64
        omega
      exact readPubkey_eq_of_memEqRange hKeyNW fun y hy => by
        change inSpan (x + ABI.accKeyOffset) 32 y at hy
        have hY : y = x + (y - x) := ((UInt64.add_comm x (y - x)).trans (UInt64.sub_add_cancel y x)).symm
        have hOff : (y - x).toNat < 88 := by
          have h1 := hy.1
          have h2 := hy.2
          rw [u64_sub_toNat_noWrap (by omega)]
          omega
        rw [hY]
        exact hMemHdr x hx (y - x) hOff
    have hDl2 : ∀ x ∈ Seven sampleWdrAccs, uB2.readU64 (x + ABI.accDataLenOffset) =
        wdrPosPre0.readU64 (x + ABI.accDataLenOffset) := fun x hx => by
      obtain ⟨hGe, hNW, _⟩ := wdrPos_seven_ge x (List.mem_cons_of_mem _ hx)
      have h80 : (ABI.accDataLenOffset : UInt64).toNat = 80 := rfl
      have hA : (x + ABI.accDataLenOffset).toNat = x.toNat + 80 := u64_add_toNat_noWrap (by omega)
      exact memReadU64_eq_of_ge hU2Mem (by omega) (by omega)
    have hWr2 : ∀ x ∈ Seven sampleWdrAccs, SplTokenSpecs.accCallerWritable wdrPosPre0 x = true →
        SplTokenSpecs.accCallerWritable uB2 x = true := fun x hx hw => by
      unfold SplTokenSpecs.accCallerWritable at hw ⊢
      rw [(hPrivEq x hx).2, (hPrivEq x hx).1,
        hMemHdr x (List.mem_append_left _ hx) ABI.accIsWritableOffset (by decide)]
      exact hw
    have hCpiH2 : CpiMemH sampleWdrAccs
        (uB2.readU8 (AccountView.dataPtr sampleWdrAccs.vault + PvOff.pdaBump)) uB2 := by
      rw [hBumpEq]
      have hMap : (Seven sampleWdrAccs).map (accKey uB2) = (Seven sampleWdrAccs).map (accKey wdrPosPre0) :=
        List.map_congr_left fun x hx => hKey2 x (List.mem_append_left _ hx)
      refine ⟨hMap.symm ▸ hCpiH0.nodup,
        hWr2 _ (by simp [Seven]) hCpiH0.wDex, hWr2 _ (by simp [Seven]) hCpiH0.wPfl,
        hWr2 _ (by simp [Seven]) hCpiH0.wDest, hWr2 _ (by simp [Seven]) hCpiH0.wDexV,
        by
          rw [hCallerId, hKey2 sampleWdrAccs.vaultAuthPda (List.mem_append_left _ (by simp [Seven])),
            show readPubkey uB2 (AccountView.keyPtr sampleWdrAccs.vault) =
              readPubkey wdrPosPre0 (AccountView.keyPtr sampleWdrAccs.vault) from
              hKey2 sampleWdrAccs.vault (by simp [Hdrs])]
          exact hCpiH0.pdaEq,
        (hKey2 sampleWdrAccs.vaultAuthPda (List.mem_append_left _ (by simp [Seven]))).symm ▸ hCpiH0.offCurve,
        by
          rw [hLinkEq, hKey2 sampleWdrAccs.percProg (by simp [Hdrs])]
          exact hCpiH0.link,
        ⟨fun x hx => (hDl2 x hx).symm ▸ hCpiH0.geom.span x hx,
         fun x hx => by
           have hx7 : x ∈ Seven sampleWdrAccs := by
             simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
             rcases hx with rfl | rfl | rfl
             all_goals simp [Seven]
           rw [hDl2 x hx7]
           exact hCpiH0.geom.lenMax x hx,
         (hDl2 sampleWdrAccs.vaultPfl (by simp [Seven])).symm ▸ hCpiH0.geom.pFit,
         (hDl2 sampleWdrAccs.destTok (by simp [Seven])).symm ▸ hCpiH0.geom.dFit,
         (hDl2 sampleWdrAccs.dexVault (by simp [Seven])).symm ▸ hCpiH0.geom.vFit⟩⟩
    have h56 : (56 : UInt64).toNat = 56 := rfl
    obtain ⟨tPv, hHw, _⟩ := hwCpi_run sampleWdrAccs 200000 mk uB2 (by decide) ⟨hSp1300, hSpHi2⟩
      hHdrMem hVM hCaller2 hCpiH2 (hCallerId.symm ▸ hCallerLen0) hNoBase
      (fun P hFr hPl hSpP => by
        obtain ⟨m1, sp1, rfl⟩ := hPl
        exact wdrPos_payment_contract
          (fun x hx => (hFr x (fun hSt => by
            have : STACK_MEM_HI.toNat ≤ sampleWdrAccs.destTok.toNat := by decide
            rcases hSt with hSt | hF
            · omega
            · exact hF)).trans (hU2Mem x hx))
          (by rw [hSpP, u64_sub_toNat_noWrap (by omega)]
              omega)
          (by rw [hSpP, u64_sub_toNat_noWrap (by omega)]
              omega)
          hTxAlloc hU2Cpi)
    exact ⟨sampleWdrAccs, mk, uB2, tPv, rfl, by omega, hHw⟩
/-- Closed inhabitant of atomic linked-CPI `VaultLpStep.vaultWithdrawCpi` with **POSITIVE PAYOUT
`payout = 200000`** AND strictly positive unrealized PnL (`posPnl = 200000 > 0`,
`navDep = 1200000 > realized = 1000000`), with `[sampleUser2Key]` ONLY outer signers. -/
theorem witness_vaultWithdrawCpi_posPnl_step :
    ∃ c' postPfl,
      VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
        sampleDbPosPnl c' ∧
      (legOf sampleLpPflPosPnlAcct 0).posPnl = 200000 ∧
      0 < (legOf sampleLpPflPosPnlAcct 0).posPnl.toNat ∧
      vaultTotalShares c' sampleVaultKey = 800000 ∧
      c'.accts sampleLpPflKey = some postPfl ∧
      VaultRealizedEquity postPfl = 800000 := by
  obtain ⟨a, mk, uB2, tPv, hPre, hRoom, hCpi⟩ := wdrPosPv_run_ok
  let bPv : TxSlotBundle sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners wdrPosPvIx
      sampleVaultLpConfig.vaultProgId 11 :=
    { hB := wdrPosPv_bounds, hLen := by decide, nonDup := fun _ => true,
      hNonDup := fun i _ => by
        have hMem := List.getElem_mem (l := txAccSpecs sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners)
          (n := i.val) (by rw [txAccSpecs_length]
                           exact Nat.lt_of_lt_of_le i.isLt (by decide))
        simpa using List.all_eq_true.mp wdrPosPv_nonDup_all _ hMem }
  have hPflLk : sampleDbPosPnl.accts sampleLpPflKey = some sampleLpPflPosPnlAcct := by
    change samplePosPnlAccts.find? (fun a => a.key == sampleLpPflKey) = some sampleLpPflPosPnlAcct
    unfold samplePosPnlAccts
    apply List.find?_cons_of_pos
    decide +kernel
  have hVltLk : sampleDbPosPnl.accts sampleVaultKey = some sampleVaultAcct := by
    change samplePosPnlAccts.find? (fun a => a.key == sampleVaultKey) = some sampleVaultAcct
    unfold samplePosPnlAccts
    rw [List.find?_cons_of_neg (by decide +kernel)]
    apply List.find?_cons_of_pos
    decide +kernel
  have hTot0 : vaultTotalShares sampleDbPosPnl sampleVaultKey = 1000000 := by
    unfold vaultTotalShares Chain.acctOrEmpty
    rw [hVltLk]
    decide +kernel
  have hLivePos : VaultLiveAt sampleVaultProgId sampleVaultKey sampleDbPosPnl :=
    ⟨⟨sampleVaultAcct, hVltLk, rfl, by decide +kernel, by decide +kernel⟩, hTot0.symm ▸ by decide⟩
  have hWr5 : ∀ m5, wdrPosPvMetas[5]? = some m5 → m5.isWritable = true := by
    intro m5 hm
    cases Option.some.inj hm
    rfl
  have hRecRO : ∀ m ∈ wdrPosPvMetas, m.isWritable = true → m.key ≠ sampleOtherRecKey := by
    have hAll : wdrPosPvMetas.all (fun m => !m.isWritable || m.key != sampleOtherRecKey) = true := by
      decide +kernel
    intro m hm hw
    have h1 := List.all_eq_true.mp hAll m hm
    rw [hw] at h1
    simpa using h1
  have hNoTrail : ∀ (j : Fin wdrPosPvMetas.length), 11 ≤ j.val → j.val < 11 + (0 : UInt64).toNat →
      (txAccSpecs sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners)[j.val].isDup = false :=
    fun j h1 h2 => by
      change j.val < 11 + 0 at h2
      omega
  have hStep : VaultLpStep sampleVaultLpConfig sampleOtherRecKey sampleOtherLpOwner .capitalFlow
      sampleDbPosPnl (commitTx sampleDbPosPnl wdrPosPvMetas wdrPosPvSigners tPv) :=
    .vaultWithdrawCpi wdrPosPvMetas wdrPosPvSigners wdrPosPvIx a 200000 mk 0 uB2 tPv bPv
      (by decide) (by decide) rfl rfl rfl hWr5 hRecRO hRoom (by decide) (by decide)
      hNoTrail (fun h => by cases h) hPre hCpi
  obtain ⟨postPfl, hPostPfl, _, hEqPost, _, _, _, _, _, hTotPost, _, _, _⟩ :=
    TypedVaultLpWdAuthGate.withdraw_authentic_pos_post_gate wdrPosPv_bounds rfl rfl rfl
      hWr5 hLivePos hPflLk rfl (by decide +kernel) (by decide +kernel) hRoom (by decide) (by decide)
      hNoTrail (fun h => by cases h) hPre hCpi
  have hReal0 : VaultRealizedEquity sampleLpPflPosPnlAcct = 1000000 := by decide +kernel
  have hBurn : (byteArrayReadU64 wdrPosPvIx 1).toNat = 200000 := by decide +kernel
  have hPnl : (legOf sampleLpPflPosPnlAcct 0).posPnl = 200000 := by decide +kernel
  refine ⟨_, postPfl, hStep, hPnl, hPnl ▸ (by decide), ?_, hPostPfl, ?_⟩
  · rw [show sampleVaultKey = sampleVaultLpConfig.vaultKey from rfl, hTotPost,
      show sampleVaultLpConfig.vaultKey = sampleVaultKey from rfl, hTot0, hBurn]
  · rw [hEqPost, hReal0]
    decide
#print axioms witness_vaultWithdrawCpi_posPnl_step
end Percolator.Verify.TypedVaultLpPosPnlWitness
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpPosPnlWitness."
