import Percolator.Verify.AbstractVaultDepositTail
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep Percolator
open LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.PercolatorVault
open Percolator.Verify.AbstractExactVaultSpecModel Percolator.Verify.AbstractExactVaultSpecFrame
open Percolator.Verify.AbstractExactVaultSpecAlgebra (deposit_pool_bounds)

/-! Compiled deposit no-dilution bounds for the handler and opcode 2 of the dispatcher. -/

namespace Percolator.Verify.AbstractVaultDeposit

local macro "depositNoDilution% " input:ident s:ident s1:ident n:ident vault:ident ix:ident progId:ident : term =>
  `(handleDepositVault $input $s = .ok () $s1 ∧
    ∃ ($n:ident : UInt64) ($vault:ident : AccountView) ($ix:ident : LeanSVM.ByteSlice) ($progId:ident receipt : Ptr)
      (vaultPfl percProg depositor depositorTok dex mint dexVault tokProg : AccountView)
      (mCtx : Ptr) (nMkts curSlot navDep : UInt64) (ready sC sM pre navOut aligned : SvmState) (amount totSh : UInt64),
      Input.parseIxOnly $input $s = .ok ($n, $vault, $ix, $progId) $s ∧
      nextCursor $vault $s = .ok receipt $s ∧ nextCursor receipt $s = .ok depositor $s ∧
      nextCursor depositor $s = .ok depositorTok $s ∧ nextCursor depositorTok $s = .ok dex $s ∧
      nextCursor dex $s = .ok vaultPfl $s ∧ nextCursor vaultPfl $s = .ok mint $s ∧
      nextCursor mint $s = .ok dexVault $s ∧ nextCursor dexVault $s = .ok tokProg $s ∧
      nextCursor tokProg $s = .ok percProg $s ∧
      depositReceiptBranch $vault receipt depositor (SvmState.readU32 $s (dataPtr receipt + PvRecOff.magic)) $s =
        .ok () ready ∧
      PercolatorVault.getClockSlot ready = .ok curSlot sC ∧
      pvDepositMktCount (dataPtr $vault) vaultPfl $n sC = .ok nMkts sM ∧
      Percolator.Verify.AbstractVaultAmmRewards.PvMktCountSpec vaultPfl $n nMkts sC ∧
      Percolator.Verify.AbstractVaultAmmRewards.pvNavCtx nMkts percProg sM = .ok mCtx pre ∧
      loadFreshPvNav (dataPtr $vault) vaultPfl percProg mCtx curSlot 1 pre = .ok (navDep, navDep) navOut ∧
      pvCheckDepositSpotAligned (dataPtr $vault) vaultPfl percProg mCtx false navOut = .ok () aligned ∧
      Percolator.Verify.AbstractVaultAmmRewards.PvOpenSpotAlignedConcl (dataPtr $vault) vaultPfl percProg mCtx navOut ∧
      (DepositReadLayout $s $vault receipt vaultPfl → nMkts.toNat ≤ 8 →
        DepositInitialReads $s sC pre navOut aligned $vault vaultPfl percProg mCtx nMkts) ∧
      amount = SvmState.readU64 $s (LeanSVM.ByteSlice.ptr $ix + 1) ∧
      totSh = aligned.readU64 (dataPtr $vault + PvOff.totalShares) ∧
      (8 ≤ aligned.stackSp.toNat →
        ∃ (mintSh newTotSh : UInt64) (sPre sPost : SvmState),
          pvApplyDepositReceipt (dataPtr receipt) (dataPtr $vault)
            (SvmState.readU32 $s (dataPtr receipt + PvRecOff.magic) != 0) curSlot amount mintSh newTotSh sPre =
              .ok () sPost ∧
          depositTransferTail percProg dex vaultPfl depositor depositorTok mint dexVault tokProg amount sPost =
            .ok () $s1 ∧
          (DepositReadLayout $s $vault receipt vaultPfl → nMkts.toNat ≤ 8 →
            sPost.readU64 (vaultPfl.dataPtr + PflOff.capital) =
              SvmState.readU64 $s (vaultPfl.dataPtr + PflOff.capital)) ∧
          (SpanValid (dataPtr receipt) PvRecOff.size → SpanValid (dataPtr $vault) PvOff.size →
            spansDisjoint (dataPtr receipt) PvRecOff.size (dataPtr $vault) PvOff.size →
            sPost.readU64 (dataPtr $vault + PvOff.totalShares) = newTotSh ∧
            (DepositSupplyLayout sPost (dataPtr $vault)
              [dex, vaultPfl, depositor, depositorTok, mint, dexVault, tokProg] →
              SvmState.readU64 $s1 (dataPtr $vault + PvOff.totalShares) = newTotSh ∧
              ∃ table u,
                let L := depositLayout (table.stackSp - 1208) dex vaultPfl depositor depositorTok mint dexVault tokProg
                CpiForwardSpec table u $s1 L.call percProg ⟨table.stackSp - 1208 + 1120, 9⟩ L.entries L.views 1208 ∧
                (LinkedCoreDepositInputs table u L percProg vaultPfl amount →
                  DepositReadLayout $s $vault receipt vaultPfl → nMkts.toNat ≤ 8 →
                  SvmState.readU64 $s1 (vaultPfl.dataPtr + PflOff.capital) =
                    SvmState.readU64 $s (vaultPfl.dataPtr + PflOff.capital) + amount ∧
                  (SvmState.readU64 $s1 (vaultPfl.dataPtr + PflOff.capital)).toNat =
                    (SvmState.readU64 $s (vaultPfl.dataPtr + PflOff.capital)).toNat + amount.toNat))) ∧
          (totSh ≠ 0 →
            Math.mulDiv64 amount totSh navDep aligned = .ok mintSh sPre ∧
            mintSh.toNat = amount.toNat * totSh.toNat / navDep.toNat ∧
            newTotSh.toNat = totSh.toNat + mintSh.toNat ∧
            mintSh.toNat * navDep.toNat ≤ amount.toNat * totSh.toNat ∧
            totSh.toNat * (navDep.toNat + amount.toNat) ≥ (totSh.toNat + mintSh.toNat) * navDep.toNat ∧
            mintSh.toNat * (navDep.toNat + amount.toNat) ≤ amount.toNat * (totSh.toNat + mintSh.toNat) ∧
            mintSh.toNat * (navDep.toNat + amount.toNat) / (totSh.toNat + mintSh.toNat) ≤ amount.toNat)))

/-- Composed spot-aligned no-dilution bounds for a successful compiled deposit.
    `amount` and `totSh` are the words the handler loads. On the pre-existing
    share arm, `mintSh` is the `mulDiv64` result and `newTotSh = totSh + mintSh`.
    `sPost.readU64 totalShares = newTotSh` after `pvApplyDepositReceipt` when the
    receipt and vault spans are valid and disjoint. The same supply reads back from `s1`
    when `DepositSupplyLayout` excludes the vault word from the CPI write windows.
    The actual staged linked-Core inputs additionally yield capital credit from `s` to `s1`. -/
theorem handleDepositVault_spot_no_dilution {input : Ptr} {s s1 : SvmState}
    (h : handleDepositVault input s = .ok () s1) : depositNoDilution% input s s1 n vault ix progId := by
  refine ⟨h, ?_⟩
  unfold handleDepositVault at h
  svm_symexec h using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg]
  split at h
  all_goals rename_i existing
  all_goals first
    | have _fresh := beq_iff_eq.mp existing
      iterate 5 rw [← bind_assoc] at h
      obtain ⟨⟨⟩, ready, hInit, h⟩ := step_bind h
      have hReceipt : depositReceiptBranch vault receipt depositor
          (s.readU32 (dataPtr receipt + PvRecOff.magic)) s = .ok () ready := by
        simpa only [depositReceiptBranch, existing, ↓reduceIte,
          Percolator.Verify.AbstractVaultAmmRewards.pvInitDepositReceipt, bind_assoc] using hInit
    | svm_symexec h
      have hReceipt : depositReceiptBranch vault receipt depositor
          (s.readU32 (dataPtr receipt + PvRecOff.magic)) s = .ok () s := by
        simp only [depositReceiptBranch, existing, Bool.false_eq_true, ↓reduceIte]
        simp [bind_ok_iff, require_ok_iff, pubkeyEq_ok_iff, hreq_22, hreq_23, hreq_24]
      let ready := s
  all_goals
    obtain ⟨minOut, hOpt, h⟩ := (do_bind_pure_ok_iff (by
      simp only [OracleAmmMatcher.ammOptIxU64, SvmPeel.PureOp.pureM]) ..).mp h
    obtain ⟨curSlot, sC, hClk, h⟩ := step_bind h
    obtain ⟨nMkts, sM, hCnt, h⟩ := step_bind h
    obtain ⟨mCtx, pre, hCtx, h⟩ :=
      Percolator.Verify.AbstractVaultAmmRewards.navCtx_bind (n := nMkts) (perc := percProg) h
    obtain ⟨⟨totCap, navDep⟩, navOut, hNav, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, aligned, hAl, h2⟩ := (bind_ok_iff ..).mp h
    replace h := h2
    clear h2
    svm_symexec h
    obtain rfl : navDep = totCap := by assumption
    have reads := fun lay count => deposit_prefix_preservation lay count hReceipt hClk hCnt hCtx hNav hAl
    refine ⟨n, vault, ix, progId, receipt, vaultPfl, percProg, depositor, depositorTok, dex, mint, dexVault,
      tokProg, mCtx, nMkts, curSlot, navDep, ready, sC, sM, pre, navOut, aligned, s.readU64 (ix.ptr + 1),
      aligned.readU64 (vault.dataPtr + PvOff.totalShares), hparse, hcursor, hcursor_1, hcursor_2, hcursor_3,
      hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, hReceipt, hClk, hCnt,
      Percolator.Verify.AbstractVaultAmmRewards.compiled_pvDepositMktCount_spec hCnt, hCtx, hNav, hAl,
      Percolator.Verify.AbstractVaultAmmRewards.compiled_pvCheckDepositSpotAligned_spec hAl,
      reads, rfl, rfl, ?_⟩
    intro hroom
    svm_symexec +split h
  all_goals
    obtain ⟨_, sPost, hApp, hTail⟩ := (bind_ok_iff ..).mp h
    have arm {C : Prop} (keep : DepositReadLayout s vault receipt vaultPfl → nMkts.toNat ≤ 8 →
        sPost.readU64 (dataPtr vaultPfl + PflOff.capital) = s.readU64 (dataPtr vaultPfl + PflOff.capital)) (c : C) :=
      And.intro keep (And.intro (fun hr hv hd =>
        have hsh := (Percolator.Verify.AbstractVaultAmmRewards.compiled_pv_applyDeposit_effects hr hv hd hApp).2.2.2.1
        And.intro hsh fun lay => And.intro ((deposit_tail_supply lay hTail).trans hsh)
          (deposit_tail_capital lay hTail keep)) c)
    first
      | refine ⟨s.readU64 (ix.ptr + 1) - DEAD_PV_SHARES, navDep + s.readU64 (ix.ptr + 1), aligned, sPost, hApp,
          hTail, arm (fun lay count => apply_deposit_capital lay (reads lay count) (SymFrame.refl _ _) hApp)
            fun hne => ?_⟩
        first
          | exact absurd hc hne
          | exact absurd hc_1 hne
          | exact absurd (beq_iff_eq.mp hc) hne
          | exact absurd (beq_iff_eq.mp hc_1) hne
      | refine ⟨m, aligned.readU64 (vault.dataPtr + PvOff.totalShares) + m, aligned₁, sPost, hApp, hTail,
          arm (fun lay count => apply_deposit_capital lay (reads lay count) (SymFrame.of_mulDiv64 hroom hmulDiv)
            hApp) fun hne => ?_⟩
        have hb := deposit_pool_bounds (s.readU64 (ix.ptr + 1)).toNat
          (aligned.readU64 (vault.dataPtr + PvOff.totalShares)).toNat navDep.toNat m.toNat
          (Nat.pos_of_ne_zero fun hz => hne (UInt64.toNat_inj.mp hz)) hmulDiv_1 hmulDiv_2
        exact ⟨hmulDiv, hmulDiv_2, MathAuto.toNat_add_eq hadd_1, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2⟩

/-- Opcode 2 of the compiled dispatcher inherits the deposit no-dilution bounds. -/
theorem dispatch_spot_no_dilution {input : Ptr} {s s1 : SvmState}
    {n : UInt64} {vault : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : Input.parseIxOnly input s = .ok (n, vault, ix, progId) s) (hOp : s.readU8 (ix.ptr + 0) = 2)
    (h : PercolatorVault.dispatch input s = .ok () s1) : depositNoDilution% input s s1 n' vault' ix' progId' :=
  handleDepositVault_spot_no_dilution (dispatch_op2_is_handleDepositVault hParse hOp h)

end Percolator.Verify.AbstractVaultDeposit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultDeposit."
