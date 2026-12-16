import Percolator.Verify.AbstractShareLedgerVaultDepositG
import Percolator.Verify.AbstractVaultQueueNiSteps
import LeanSVM.Verify.Hygiene

/-!
Prefix NAV readback (`dep_prefix_nav_eq_totCap`) and vault config preservation
(`dep_apply_preserves_vault_cfg`) for compiled Op 2 (`DepositVault`).
-/

namespace Percolator.Verify.AbstractVaultQueueCpiDepNav

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec
open Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerVaultDeposit
open Percolator.Verify.AbstractVaultDeposit Percolator.Verify.AbstractVaultQueueNiSteps

private theorem pvDepositMktCount_state_eq {vData : Ptr} {pfl : AccountView} {n cnt : UInt64}
    {s t : SvmState} (h : pvDepositMktCount vData pfl n s = .ok cnt t) : t = s := by
  unfold pvDepositMktCount at h
  svm_symexec +split h
  all_goals exact hpost

/-- `depositPrefix` forces `nav.toNat = vaultNavNat s a.vaultPfl` via `loadFreshPvNav_totCap`
and `nav == capital` (ZERO `DepositNavGeometry` or `NavScanInputs` needed!). -/
theorem dep_prefix_nav_eq_totCap {a : DepositAccounts} {amount minOut slot nav : UInt64}
    {s t : SvmState} (room : MathSpecs.StackRoom s 2400)
    (pflSpan : SpanValid a.vaultPfl.dataPtr PflOff.size)
    (run : depositPrefix a amount s = .ok (minOut, slot, nav) t) :
    nav.toNat = vaultNavNat s a.vaultPfl := by
  unfold depositPrefix at run
  obtain ⟨mo, s1, hOpt, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨sl, s2, hClk, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨cnt, s3, hCnt, run⟩ := (bind_ok_iff ..).mp run
  have hOptS : s1 = s := by
    unfold OracleAmmMatcher.ammOptIxU64 at hOpt
    split at hOpt
    all_goals cases hOpt
    all_goals rfl
  subst s1
  have hLo := room.1
  obtain ⟨-, -, hSp2, hOut2, -⟩ := DoStep.do_getSlot_ok (by omega) room.2
    (AbstractVaultAmmRewards.pv_getClockSlot_eq _ _ _ hClk)
  have hCntS : s3 = s2 := pvDepositMktCount_state_eq hCnt
  subst s3
  have hAfter (st : AccountView) (run' : (do
      let ctx ← stackAlloc 24
      storeU64 ctx 0 st
      storeU64 ctx 8 a.percProg.keyPtr
      storeU64 ctx 16 cnt
      let (capital, nav') ← loadFreshPvNav a.vault.dataPtr a.vaultPfl a.percProg ctx sl 1
      pvCheckDepositSpotAligned a.vault.dataPtr a.vaultPfl a.percProg ctx
      SolanaM.require (nav' == capital) PErr.nonzeroState
      let cap ← loadU64 a.vault.dataPtr PvOff.depositCap
      let post ← checkedAdd64 nav' amount
      if cap > 0 then SolanaM.require (post <= cap) VErr.capExceeded
      pure (mo, sl, nav')) s2 = .ok (minOut, slot, nav) t) :
      nav.toNat = vaultNavNat s a.vaultPfl := by
    obtain ⟨ctx, s5, hAl, run'⟩ := (bind_ok_iff ..).mp run'
    obtain ⟨_, s6, hW1, run'⟩ := (bind_ok_iff ..).mp run'
    obtain ⟨_, s7, hW2, run'⟩ := (bind_ok_iff ..).mp run'
    obtain ⟨_, s8, hW3, run'⟩ := (bind_ok_iff ..).mp run'
    obtain ⟨⟨cap, nav'⟩, s9, hNav, run'⟩ := (bind_ok_iff ..).mp run'
    obtain ⟨_, s10, hSpot, run'⟩ := (bind_ok_iff ..).mp run'
    obtain ⟨_, s11, hEq, run'⟩ := (bind_ok_iff ..).mp run'
    obtain ⟨_, s12, hCap, run'⟩ := (bind_ok_iff ..).mp run'
    obtain ⟨_, s13, hAdd, run'⟩ := (bind_ok_iff ..).mp run'
    have hReq : nav' = cap := beq_iff_eq.mp ((require_ok_iff ..).mp hEq).1
    have hNavEq : nav = cap := by
      split at run'
      · obtain ⟨_, _, _, run'⟩ := (bind_ok_iff ..).mp run'
        cases run'
        exact hReq
      · cases run'
        exact hReq
    have hS2Sp : 216 ≤ s2.stackSp.toNat ∧ s2.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      have := room.2
      rw [hSp2, u64_sub_toNat_noWrap (by change 40 ≤ s.stackSp.toNat
                                         omega)]
      change 216 ≤ s.stackSp.toNat - 40 ∧ s.stackSp.toNat - 40 ≤ STACK_MEM_HI.toNat
      omega
    have hAlEq : ctx = s2.stackSp - 24 ∧ s5 = { s2 with stackSp := s2.stackSp - 24 } := by
      cases hAl
      exact ⟨rfl, rfl⟩
    have hCtxNat : ctx.toNat = s2.stackSp.toNat - 24 := by
      rw [hAlEq.1, UInt64.toNat_sub_of_le s2.stackSp 24 (UInt64.le_iff_toNat_le.mpr (by
        change 24 ≤ s2.stackSp.toNat
        omega))]
      rfl
    have hW1Eq := (storeU64_ok_iff ctx 0 st () s5 s6).mp hW1
    have hW2Eq := (storeU64_ok_iff ctx 8 a.percProg.keyPtr () s6 s7).mp hW2
    have hW3Eq := (storeU64_ok_iff ctx 16 cnt () s7 s8).mp hW3
    have hS8Sp : 192 ≤ s8.stackSp.toNat ∧ s8.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      rw [hW3Eq, hW2Eq, hW1Eq, hAlEq.2]
      change 192 ≤ (s2.stackSp - 24).toNat ∧ (s2.stackSp - 24).toNat ≤ STACK_MEM_HI.toNat
      rw [← hAlEq.1, hCtxNat]
      omega
    have hCapEq := loadFreshPvNav_totCap hS8Sp.1 hS8Sp.2 pflSpan hNav
    have hMem8 : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s8.mem x = s.mem x := fun x hx => by
      have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      have hOut (st0 : SvmState) (k v : UInt64) (hk : k.toNat + 8 ≤ 24) :
          (st0.writeU64 (ctx + k) v).mem x = st0.mem x :=
        SplTokenSpecs.writeU64_mem_outside_buf st0 ctx k v x 24 (by omega) hk (fun hIn => by
          unfold inSpanNat at hIn
          omega)
      rw [hW3Eq, hW2Eq, hW1Eq, hOut _ 16 cnt (by decide), hOut _ 8 _ (by decide),
        hOut _ 0 st (by decide), hAlEq.2]
      exact hOut2 x (Nat.not_lt.mpr hx)
    have hNavSame : vaultNavNat s8 a.vaultPfl = vaultNavNat s a.vaultPfl := by
      have hRd (off : UInt64) (hFit : off.toNat + 8 ≤ PflOff.size.toNat) :
          s8.readU64 (a.vaultPfl.dataPtr + off) = s.readU64 (a.vaultPfl.dataPtr + off) := by
        have hSub := pflSpan.field_noWrap hFit
        exact readU64_eq_of_memEqRange (by omega) (fun x hx => by
          unfold inSpan at hx
          exact hMem8 x (by omega))
      unfold vaultNavNat
      rw [hRd PflOff.capital (by decide), hRd PflOff.totalLockedMm (by decide)]
    rw [hNavEq, hCapEq, hNavSame]
  split at run
  · obtain ⟨st, s4, hSt, run⟩ := (bind_ok_iff ..).mp run
    cases ((nextCursor_ok_iff ..).mp hSt).1
    exact hAfter st run
  · obtain ⟨st, s4, hSt, run⟩ := (bind_ok_iff ..).mp run
    cases hSt
    exact hAfter 0 run

/-- `pvApplyDepositReceipt` preserves the immutable vault config fields (`magic`, `percProg`,
`vaultPortfolio`) and writes `totalShares = total`. -/
theorem dep_apply_preserves_vault_cfg {rData vData : Ptr} {existing : Bool}
    {curSlot amount minted total : UInt64} {s t : SvmState}
    (recSpan : SpanValid rData PvRecOff.size) (poolSpan : SpanValid vData PvOff.size)
    (separate : spansDisjoint rData PvRecOff.size vData PvOff.size)
    (run : pvApplyDepositReceipt rData vData existing curSlot amount minted total s = .ok () t) :
    t.readU32 (vData + PvOff.magic) = s.readU32 (vData + PvOff.magic) ∧
    readPubkey t (vData + PvOff.percProg) = readPubkey s (vData + PvOff.percProg) ∧
    readPubkey t (vData + PvOff.vaultPortfolio) = readPubkey s (vData + PvOff.vaultPortfolio) ∧
    t.readU64 (vData + PvOff.totalShares) = total := by
  unfold pvApplyDepositReceipt at run
  svm_symexec +split run using [accruePvReceipt]
  all_goals refine ⟨?_, ?_, ?_, ?_⟩
  all_goals svm_pres_close

#print axioms dep_prefix_nav_eq_totCap
#print axioms dep_apply_preserves_vault_cfg

end Percolator.Verify.AbstractVaultQueueCpiDepNav

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultQueueCpiDepNav."
