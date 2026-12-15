import Percolator.Verify.AbstractVaultDepositCpi

/-!
A downstream no-dilution witness for the serialized open-vault deposit fixture.
Composes `TypedVaultDepositWitness`, `TypedVaultDepositNavPost`, and `AbstractVaultDepositCpi`
to prove `open_vault_deposit_dispatch_no_dilution_witness` at full dispatch + linked-Core +
fresh-NAV replay tier (issue #108).
-/

open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.PercolatorVault
open Percolator.Verify.TypedVaultDepositNoDilution Percolator.Verify.TypedVaultDepositNavPost
open Percolator.Verify.AbstractVaultDepositCpi
open LeanSVM.Verify.SymExec LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiCommitAuto

namespace Percolator.Verify.AbstractVaultDepositWitness

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns ← getCurrNamespace
  let addFrom (pfx : String) (names : List String) := do
    for (name, _) in env.constants.toList do
      if name.toString.startsWith pfx then
        let short := name.toString.splitOn "." |>.getLast!
        if names.contains short then
          modifyEnv fun cur => Lean.addAlias cur (ns ++ Name.mkSimple short) name
  addFrom "_private.Percolator.Verify.TypedVaultDepositNavPost.0."
    ["dispatch_pricing_mint", "nav_agreement_of_transfer", "trailCursors_preserved"]
  addFrom "_private.Percolator.Verify.TypedVaultDepositWitness.0."
    ["s0", "vault", "receipt", "depositor", "token", "dex", "vaultPfl", "mint", "dexVault", "tokProg",
     "perc", "mkt", "sPost", "sPre", "aligned", "pricing", "readLayout", "mintRun", "receiptRun",
     "scanInputs", "supplyLayout", "navGeometry", "prefixFrame", "staged", "stageRun",
     "stageDeposit_spec", "stackStage", "inv", "infos", "cA", "cpfl", "cix", "fastCallee",
     "coreInputs", "amountWord", "addNat"]

private theorem pfl_capital_credited {t ct : SvmState}
    (run : Core.dispatch ACC_MEM_LO fastCallee = .ok () ct)
    (hLen1 : ct.readU64 (cA 1 + 80) = (infos[1]'(by decide)).dataLen)
    (hMem : ∀ x, t.mem x = CommittedMem ct x) : t.readU64 (vaultPfl.dataPtr + PflOff.capital) = 2000 := by
  have hCtCap : ct.readU64 (cpfl.dataPtr + PflOff.capital) = 2000 := by
    have hCore := (core_dispatch_collateral_credit coreInputs rfl run).1
    have hCap0 : fastCallee.readU64 (cpfl.dataPtr + PflOff.capital) = 1000 := by decide +kernel
    change ct.readU64 (coreInputs.pfl.dataPtr + PflOff.capital) = 2000
    rw [hCore]
    change fastCallee.readU64 (cpfl.dataPtr + PflOff.capital) + fastCallee.readU64 (cix.ptr + 1) = 2000
    rw [hCap0, amountWord]
    decide +kernel
  have rb := pfl_slot_rb ct
  have hInfoLen := rb.2.1.trans hLen1
  have hEq : memReadU64 t.mem (vaultPfl.dataPtr + PflOff.capital) =
      memReadU64 ct.mem (cpfl.dataPtr + PflOff.capital) := by
    refine memReadU64_eq_of_8bytes_ptrs fun k hk => ?_
    have hV : vaultPfl.dataPtr + PflOff.capital + UInt64.ofNat k =
        vaultPfl.dataPtr + UInt64.ofNat (88 + k) := addNat vaultPfl.dataPtr 88 k
    have hC : cpfl.dataPtr + PflOff.capital + UInt64.ofNat k =
        cpfl.dataPtr + UInt64.ofNat (88 + k) := addNat cpfl.dataPtr 88 k
    rw [hV, hC, hMem]
    unfold CommittedMem
    have hWin : ∃ w ∈ inv.infos.filterMap
        (cpiWriteWindowOf staged.mem (commitCpiCalleeWritable staged.mem inv ct) inv · .committed),
        w.contains (vaultPfl.dataPtr + UInt64.ofNat (88 + k)) = true := by
      refine ⟨⟨(infos[1]'(by decide)).lamportsPtr, true, (infos[1]'(by decide)).ownerPtr,
        (infos[1]'(by decide)).infoPtr, (infos[1]'(by decide)).dataPtr,
        (infos[1]'(by decide)).dataLen, true⟩, ?_, ?_⟩
      · refine List.mem_filterMap.mpr ⟨infos[1]'(by decide), by simp [inv, infos], ?_⟩
        unfold cpiWriteWindowOf
        have hCom : (CpiWritebackMode.committed == .committed) = true := rfl
        have hDl : cpiWritebackDataLen (infos[1]'(by decide)).dataLen (infos[1]'(by decide)).dataLen =
            (infos[1]'(by decide)).dataLen := by
          unfold cpiWritebackDataLen cpiCappedDataLen
          have hLe : (infos[1]'(by decide)).dataLen ≤ MAX_ACCOUNT_DATA_LEN := by decide +kernel
          have hGt : ¬ ((infos[1]'(by decide)).dataLen > (infos[1]'(by decide)).dataLen) := Nat.lt_irrefl _
          simp only [hGt, ↓reduceIte, hLe]
        simp only [pfl_writable, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hCom,
          Bool.true_or, Bool.or_true, hInfoLen, hDl]
      · unfold CpiWriteWindow.contains
        have hAdd : (vaultPfl.dataPtr + UInt64.ofNat (88 + k)).toNat = vaultPfl.dataPtr.toNat + (88 + k) :=
          u64_add_ofNat_toNat_noWrap (by
            change 17179921720 + (88 + k) < 2 ^ 64
            omega)
        have hLt : vaultPfl.dataPtr + UInt64.ofNat (88 + k) - (infos[1]'(by decide)).dataPtr <
            (infos[1]'(by decide)).dataLen := by
          change vaultPfl.dataPtr + UInt64.ofNat (88 + k) - vaultPfl.dataPtr < 976
          rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
            rw [hAdd]
            omega)), hAdd]
          change vaultPfl.dataPtr.toNat + (88 + k) - vaultPfl.dataPtr.toNat < 976
          omega
        simp only [decide_eq_true hLt, Bool.or_true, Bool.and_true]
    rw [List.any_eq_true.mpr hWin]
    simp only [↓reduceIte]
    exact rb.2.2.2.2 (88 + k) (by omega)
  exact hEq.trans hCtCap

private theorem opRead : s0.readU8 (pricing.ix.ptr + 0) = 2 := by decide +kernel
private theorem amtRead : s0.readU64 (pricing.ix.ptr + 1) = 1000 := by decide +kernel
private theorem alSupRead : pricing.aligned.readU64 (vault.dataPtr + PvOff.totalShares) = 1000 := by decide +kernel
private theorem alRoom : 8 ≤ pricing.aligned.stackSp.toNat := by decide +kernel
private theorem lock0Read : s0.readU64 (vaultPfl.dataPtr + PflOff.totalLockedMm) = 0 := by decide +kernel
private theorem cap0Read : s0.readU64 (vaultPfl.dataPtr + PflOff.capital) = 1000 := by decide +kernel
private theorem sup0Read : s0.readU64 (vault.dataPtr + PvOff.totalShares) = 1000 := by decide +kernel
private theorem s0Room : MathSpecs.StackRoom s0 216 := by
  unfold MathSpecs.StackRoom
  decide +kernel
private theorem sPostStageRoom : MathSpecs.StackRoom sPost 1264 := by
  unfold MathSpecs.StackRoom
  decide +kernel
private theorem sPostBoundRoom : MathSpecs.StackRoom sPost (216 + 56 + 1208) := by
  unfold MathSpecs.StackRoom
  decide +kernel
private theorem preNavEq : (1000 : UInt64).toNat =
    (s0.readU64 (vaultPfl.dataPtr + PflOff.capital)).toNat +
      (s0.readU64 (vaultPfl.dataPtr + PflOff.totalLockedMm)).toNat := by
  rw [cap0Read, lock0Read]
  decide

private theorem magicRead : (s0.readU32 (pricing.receipt.dataPtr + PvRecOff.magic) != 0) = true := by
  decide +kernel
private theorem applyRunEq : pvApplyDepositReceipt pricing.receipt.dataPtr pricing.vault.dataPtr
    (s0.readU32 (pricing.receipt.dataPtr + PvRecOff.magic) != 0) pricing.slot
    (s0.readU64 (pricing.ix.ptr + 1)) 1000
    (s0.readU64 (pricing.vault.dataPtr + PvOff.totalShares) + 1000) sPre = .ok () sPost := by
  rw [magicRead, amtRead, show s0.readU64 (pricing.vault.dataPtr + PvOff.totalShares) = 1000 from sup0Read,
    show (1000 : UInt64) + 1000 = 2000 from by decide]
  exact receiptRun
private theorem mulRunEq : Math.mulDiv64 (s0.readU64 (pricing.ix.ptr + 1))
    (pricing.aligned.readU64 (pricing.vault.dataPtr + PvOff.totalShares)) pricing.nav pricing.aligned =
      .ok 1000 sPre := by
  change Math.mulDiv64 (s0.readU64 (pricing.ix.ptr + 1))
    (pricing.aligned.readU64 (vault.dataPtr + PvOff.totalShares)) 1000 aligned = .ok 1000 sPre
  rw [amtRead, alSupRead]
  exact mintRun

private theorem bind_at {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s t : SvmState} {a : α} (run : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, run]

private theorem dispatch_tail_witness :
    ∃ s1 ct,
      PercolatorVault.dispatch ACC_MEM_LO s0 = .ok () s1 ∧
      depositTransferTail pricing.perc pricing.dex pricing.pfl pricing.depositor pricing.token
        pricing.mint pricing.dexVault pricing.tokProg (s0.readU64 (pricing.ix.ptr + 1)) sPost = .ok () s1 ∧
      Core.dispatch ACC_MEM_LO fastCallee = .ok () ct ∧
      MemStackOr fastCallee ct allWrite ∧ HdrKept ct ∧ ∀ x, s1.mem x = CommittedMem ct x := by
  obtain ⟨s1, run⟩ := Percolator.Verify.TypedVaultDepositWitness.open_vault_deposit_dispatch_exists
  obtain ⟨_, m, total, mintState, postState, applied, transferred, _, arithmetic⟩ :=
    dispatch_pricing_mint pricing opRead run readLayout (by decide) alRoom
  obtain ⟨hmul, htotal, _, _, _⟩ := arithmetic (by
    change pricing.aligned.readU64 (vault.dataPtr + PvOff.totalShares) ≠ 0
    rw [alSupRead]
    decide)
  cases hmul.symm.trans mulRunEq
  rw [show total = s0.readU64 (pricing.vault.dataPtr + PvOff.totalShares) + (1000 : UInt64) from
    UInt64.toNat_inj.mp (by rw [UInt64.toNat_add, ← htotal, Nat.mod_eq_of_lt total.toNat_lt])] at applied
  have postEq : postState = sPost := (SvmStep.ok.inj (applied.symm.trans applyRunEq)).2
  rw [postEq] at transferred
  obtain ⟨t, ct, sysRun, coreRun, frame, hHdr, hMem⟩ := syscall_witness
  have shape := (stageDeposit_spec sPostStageRoom stageRun).2
  rw [stackStage] at shape
  simp only [UInt64.reduceAdd] at shape
  have tailT : depositTransferTail perc dex vaultPfl depositor token mint dexVault tokProg 1000 sPost = .ok () t := by
    rw [shape, bind_at sysRun]
    rfl
  have tailS1 : depositTransferTail perc dex vaultPfl depositor token mint dexVault tokProg 1000 sPost = .ok () s1 := by
    have hT := transferred
    dsimp only [pricing] at hT
    rwa [show s0.readU64 (17180008016 + 1) = 1000 from amtRead] at hT
  have hEqSt : s1 = t := (SvmStep.ok.inj (tailS1.symm.trans tailT)).2
  subst hEqSt
  exact ⟨s1, ct, run, transferred, coreRun, frame, hHdr, hMem⟩

/-- Dispatch credits the open portfolio and satisfies all three no-dilution bounds. -/
theorem open_vault_deposit_dispatch_no_dilution_witness :
    ∃ s1 before after,
      PercolatorVault.dispatch ACC_MEM_LO s0 = .ok () s1 ∧
      evalFreshPvNav vault.dataPtr vaultPfl perc [mkt] 100 s0 = .ok (1000, 1000) before ∧
      evalFreshPvNav vault.dataPtr vaultPfl perc [mkt] 100 s1 = .ok (2000, 2000) after ∧
      s1.readU64 (vault.dataPtr + PvOff.totalShares) = 2000 ∧
      s1.readU64 (vaultPfl.dataPtr + PflOff.capital) = 2000 ∧
      1000 * vaultNavNat s0 vaultPfl ≤ 1000 * (s0.readU64 (vault.dataPtr + PvOff.totalShares)).toNat ∧
      (s0.readU64 (vault.dataPtr + PvOff.totalShares)).toNat * vaultNavNat s1 vaultPfl ≥
        (s1.readU64 (vault.dataPtr + PvOff.totalShares)).toNat * vaultNavNat s0 vaultPfl ∧
      1000 * vaultNavNat s1 vaultPfl ≤ 1000 * (s1.readU64 (vault.dataPtr + PvOff.totalShares)).toNat := by
  obtain ⟨s1, ct, run, transferred, coreRun, frame, hHdr, hMem⟩ := dispatch_tail_witness
  have tailS1 : depositTransferTail perc dex vaultPfl depositor token mint dexVault tokProg 1000 sPost = .ok () s1 := by
    have hT := transferred
    dsimp only [pricing] at hT
    rwa [show s0.readU64 (17180008016 + 1) = 1000 from amtRead] at hT
  have hSup : s1.readU64 (vault.dataPtr + PvOff.totalShares) = 2000 :=
    (deposit_tail_supply supplyLayout tailS1).trans
      (Percolator.Verify.TypedVaultAmmRewards.compiled_pv_applyDeposit_effects
        readLayout.receiptValid readLayout.vaultValid readLayout.receiptVault receiptRun).2.2.2.1
  have hCap : s1.readU64 (vaultPfl.dataPtr + PflOff.capital) = 2000 :=
    pfl_capital_credited coreRun (hHdr 1 (by decide)).2.1 hMem
  have afterRoom : MathSpecs.StackRoom s1 216 := by
    obtain ⟨_, _, _, step, _, _, spec, _, _⟩ :=
      deposit_tail_spec supplyLayout.room supplyLayout.nonzero supplyLayout.headers tailS1
    exact ⟨by
      have := sPostBoundRoom.1
      have := spec.frame.stack.1
      have := step.1
      omega, Nat.le_trans spec.frame.stack.2 (Nat.le_trans step.2 sPostBoundRoom.2)⟩
  have hHdrS1 : RegionAgreement sPost s1 pricing.pfl 88 := pfl_header_preserved hHdr hMem
  have hPflS1 : ∀ n < PflOff.size.toNat, n < 88 ∨ 96 ≤ n →
      s1.mem (pricing.pfl.dataPtr + UInt64.ofNat n) = sPost.mem (pricing.pfl.dataPtr + UInt64.ofNat n) := by
    intro n fit out
    have hPfl : pricing.pfl = vaultPfl := rfl
    rw [hPfl]
    exact pfl_noncapital_preserved frame hMem n fit out
  have agree := nav_agreement_of_transfer pricing readLayout supplyLayout scanInputs navGeometry s0Room
    prefixFrame transferred hHdrS1 hPflS1
  obtain ⟨before, preNav⟩ := evalFreshPvNav_of_scan (nav := 1000) scanInputs agree.header.valid
    agree.vaultKey.valid s0Room rfl preNavEq
  have hLock : s1.readU64 (vaultPfl.dataPtr + PflOff.totalLockedMm) =
      s0.readU64 (vaultPfl.dataPtr + PflOff.totalLockedMm) := by
    have h := (portfolio_noncapital_region agree.valid
      (off := PflOff.totalLockedMm) (width := 8) (by decide) (Or.inl (by decide))
      agree.portfolio).readU64 (off := 0) (by decide)
    have hPfl : pricing.pfl = vaultPfl := rfl
    rw [hPfl] at h
    simpa only [UInt64.add_zero] using h
  obtain ⟨after, postNav⟩ := evalFreshPvNav_of_scan (nav := 2000) (scanInputs.preserved agree)
    agree.header.valid agree.vaultKey.valid afterRoom
    (trailCursors_preserved agree.headers rfl) (by
      rw [hCap, hLock, lock0Read]
      decide)
  have hNav0 : vaultNavNat s0 vaultPfl = 1000 := by
    unfold vaultNavNat
    rw [cap0Read, lock0Read]
    decide
  have hNav1 : vaultNavNat s1 vaultPfl = 2000 := by
    unfold vaultNavNat
    rw [hCap, hLock, lock0Read]
    decide
  refine ⟨s1, before, after, run, preNav, postNav, hSup, hCap, ?_, ?_, ?_⟩
  · rw [hNav0, sup0Read]
    decide
  · rw [hNav0, hNav1, sup0Read, hSup]
    decide
  · rw [hNav1, hSup]
    decide

end Percolator.Verify.AbstractVaultDepositWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultDepositWitness."
