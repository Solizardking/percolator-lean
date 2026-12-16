import Percolator.Verify.AbstractShareLedgerVaultDepositG
import Percolator.Verify.TypedVaultQueueNiSteps
import LeanSVM.Verify.Hygiene

/-!
Prefix NAV readback (`dep_prefix_nav_eq_totCap`) and vault config preservation
(`dep_apply_preserves_vault_cfg`) for compiled Op 2 (`DepositVault`).
-/

namespace Percolator.Verify.TypedVaultQueueCpiDepNav

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec
open Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerVaultDeposit
open Percolator.Verify.AbstractVaultDeposit Percolator.Verify.TypedVaultQueueNiSteps

private theorem writeU64_mem_out (st : SvmState) (p v x : Ptr) (h : ¬ inSpan p 8 x)
    (hNW : p.toNat + 8 ≤ 2 ^ 64) : (st.writeU64 p v).mem x = st.mem x := by
  have hNe (k : Nat) (hk : k < 8) : (x == p + UInt64.ofNat k) = false :=
    beq_false_of_ne (fun he => h (by
      unfold inSpan
      have hAdd : (p + UInt64.ofNat k).toNat = p.toNat + k := u64_add_ofNat_toNat_noWrap (by omega)
      rw [he, hAdd]
      change p.toNat ≤ p.toNat + k ∧ p.toNat + k < p.toNat + 8
      omega))
  have h0 : (x == p) = false := by simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using hNe 0 (by decide)
  have h1 : (x == p + 1) = false := hNe 1 (by decide)
  have h2 : (x == p + 2) = false := hNe 2 (by decide)
  have h3 : (x == p + 2 + 1) = false := by
    rw [u64_add_assoc]
    exact hNe 3 (by decide)
  have h4 : (x == p + 4) = false := hNe 4 (by decide)
  have h5 : (x == p + 4 + 1) = false := by
    rw [u64_add_assoc]
    exact hNe 5 (by decide)
  have h6 : (x == p + 4 + 2) = false := by
    rw [u64_add_assoc]
    exact hNe 6 (by decide)
  have h7 : (x == p + 4 + 2 + 1) = false := by
    rw [u64_add_assoc, u64_add_assoc]
    exact hNe 7 (by decide)
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
    h0, h1, h2, h3, h4, h5, h6, h7, Bool.false_eq_true, ↓reduceIte]

private theorem req_state_eq {b : Bool} {e : UInt64} {u : Unit} {s t : SvmState}
    (h : SolanaM.require b e s = .ok u t) : t = s := by
  unfold SolanaM.require at h
  split at h
  · cases h
    rfl
  · cases h

private theorem pvDepositMktCount_state_eq {vData : Ptr} {pfl : AccountView} {n cnt : UInt64}
    {s t : SvmState} (h : pvDepositMktCount vData pfl n s = .ok cnt t) : t = s := by
  unfold pvDepositMktCount at h
  svm_symexec +split h
  all_goals exact hpost

private theorem nextCursor_state_eq {v next : AccountView} {s t : SvmState}
    (h : AccountView.nextCursor v s = .ok next t) : t = s := by
  unfold AccountView.nextCursor at h
  obtain ⟨dup, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  cases h1
  split at h
  · obtain ⟨_, s2, h2, h⟩ := (bind_ok_iff ..).mp h
    cases h2
    cases h
    rfl
  · cases h
    rfl

private theorem getClockSlot_acc_mem {sl : UInt64} {s t : SvmState}
    (room : MathSpecs.StackRoom s 40) (hClk : PercolatorVault.getClockSlot s = .ok sl t) :
    (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x) ∧
    s.stackSp.toNat - 40 ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ s.stackSp.toNat := by
  unfold PercolatorVault.getClockSlot at hClk
  obtain ⟨buf, s1, hAl, hClk⟩ := (bind_ok_iff ..).mp hClk
  have hAlEq : buf = s.stackSp - 40 ∧ s1 = { s with stackSp := s.stackSp - 40 } := by
    cases hAl
    exact ⟨rfl, rfl⟩
  obtain ⟨rc, s2, hSys, hClk⟩ := (bind_ok_iff ..).mp hClk
  obtain ⟨_, s3, hReq, hLd⟩ := (bind_ok_iff ..).mp hClk
  have hS3 : s3 = s2 := by
    unfold SolanaM.require at hReq
    split at hReq
    · cases hReq
      rfl
    · cases hReq
  subst s3
  cases hLd
  have hBN : buf.toNat = s.stackSp.toNat - 40 := by
    rw [hAlEq.1, UInt64.toNat_sub_of_le s.stackSp 40 (UInt64.le_iff_toNat_le.mpr (by
      have := room.1
      change 40 ≤ s.stackSp.toNat
      omega))]
    rfl
  have hSp := room.1
  have hHi := room.2
  have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  unfold sysGetClock at hSys
  split at hSys
  · cases hSys
    cases hReq
  · split at hSys
    · cases hSys
    · cases hSys
      have hOutW (st0 : SvmState) (k v x : UInt64) (hk : k.toNat + 8 ≤ 40)
          (hx : STACK_MEM_HI.toNat ≤ x.toNat) :
          (st0.writeU64 (buf + k) v).mem x = st0.mem x := by
        have hAdd : (buf + k).toNat = buf.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
        exact writeU64_mem_out st0 (buf + k) v x (fun hIn => by
          unfold inSpan at hIn
          rw [hAdd] at hIn
          change buf.toNat + k.toNat ≤ x.toNat ∧ x.toNat < buf.toNat + k.toNat + 8 at hIn
          omega) (by omega)
      refine ⟨fun x hx => ?_, ?_, ?_⟩
      · rw [hOutW _ 32 _ x (by decide) hx, hOutW _ 24 _ x (by decide) hx,
          hOutW _ 16 _ x (by decide) hx, hOutW _ 8 _ x (by decide) hx,
          show (s1.writeU64 buf s1.slot).mem x = s1.mem x from by
            have := hOutW s1 0 s1.slot x (by decide) hx
            rwa [u64_add_0] at this, hAlEq.2]
      · rw [hAlEq.2]
        change s.stackSp.toNat - 40 ≤ (s.stackSp - 40).toNat
        rw [← hAlEq.1, hBN]
        exact Nat.le_refl _
      · rw [hAlEq.2]
        change (s.stackSp - 40).toNat ≤ s.stackSp.toNat
        rw [← hAlEq.1, hBN]
        omega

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
    · cases hOpt
      rfl
    · cases hOpt
      rfl
  subst s1
  have hClkFr := getClockSlot_acc_mem ⟨by have := room.1
                                          omega, room.2⟩ hClk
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
    have hReq : nav' = cap := by
      unfold SolanaM.require at hEq
      split at hEq
      · rename_i hT
        exact beq_iff_eq.mp hT
      · cases hEq
    have hNavEq : nav = cap := by
      split at run'
      · obtain ⟨_, _, _, run'⟩ := (bind_ok_iff ..).mp run'
        cases run'
        exact hReq
      · cases run'
        exact hReq
    have hS2Sp : 216 ≤ s2.stackSp.toNat ∧ s2.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      have := room.1
      have := room.2
      have := hClkFr.2.1
      have := hClkFr.2.2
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
          (st0.writeU64 (ctx + k) v).mem x = st0.mem x := by
        have hAdd : (ctx + k).toNat = ctx.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
        exact writeU64_mem_out st0 (ctx + k) v x (fun hIn => by
          unfold inSpan at hIn
          rw [hAdd] at hIn
          change ctx.toNat + k.toNat ≤ x.toNat ∧ x.toNat < ctx.toNat + k.toNat + 8 at hIn
          omega) (by omega)
      rw [hW3Eq, hW2Eq, hW1Eq, hOut _ 16 cnt (by decide), hOut _ 8 _ (by decide),
        hOut _ 0 st (by decide), hAlEq.2]
      exact hClkFr.1 x hx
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
    have hEq4 : s4 = s2 := nextCursor_state_eq hSt
    subst s4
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
  all_goals
    refine ⟨?_, ?_, ?_, ?_⟩
    · svm_pres_close
    · svm_pres_close
    · svm_pres_close
    · svm_pres_close

#print axioms dep_prefix_nav_eq_totCap
#print axioms dep_apply_preserves_vault_cfg

end Percolator.Verify.TypedVaultQueueCpiDepNav

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiDepNav."
