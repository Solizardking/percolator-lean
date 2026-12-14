import Percolator.Verify.TypedInsDelayedExitCoreReadback
import Percolator.Verify.TypedAuthenticCorePoolHelpers
import LeanSVM.Verify.Hygiene
/-! VM-level exact readback on `dex`, `mkt`, and `vault` header for compiled `Core.dispatch` Op 9. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedInsDelayedExitDirectReadback
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
  LeanSVM.Verify.SymExec LeanSVM.Verify.PeelFrameAuto
open Percolator Percolator.Core Percolator.Core.VaultOps Percolator.InsuranceModule
  Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCorePoolHelpers
  Percolator.Verify.TypedInsDelayedExitCoreReadback

private theorem pubkeyIsZero_pure {p : Ptr} {b : Bool} {s s' : SvmState}
    (h : Kernels.pubkeyIsZero p s = .ok b s') : s' = s := by
  unfold Kernels.pubkeyIsZero at h
  svm_symexec h
  exact hpost
private theorem checkDexVaultAndMint_pure {d : Ptr} {m v t : AccountView} {s s' : SvmState}
    (h : Kernels.checkDexVaultAndMint d m v t s = .ok () s') : s' = s := by
  unfold Kernels.checkDexVaultAndMint Kernels.checkTokenProg at h
  svm_symexec h
  exact hpost
private theorem slot_bounds_flat {cs : SvmState} {specs : List SerializedAccSpec} {k : Nat}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 9) (hk : k < specs.length) (hnd : (specs[k]'hk).isDup = false) :
    ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs k).toNat ∧
    cs.readU64 (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset) = (specs[k]'hk).dataLen ∧
    (accPtr ACC_MEM_LO specs k).toNat + 88 + (specs[k]'hk).dataLen.toNat + 10240 ≤
      (accPtr ACC_MEM_LO specs k).toNat + (specs[k]'hk).stride.toNat ∧
    (accPtr ACC_MEM_LO specs k).toNat + (specs[k]'hk).stride.toNat < 2 ^ 64 := by
  have h := nonDup_slot_bounds hv hk hnd
  dsimp only at h
  have hDl := h.2.2.1
  have h10240 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  rw [hDl, h10240] at h
  exact ⟨h.2.1, hDl, h.2.2.2.2.1, h.2.2.2.2.2⟩
private theorem disj_span_out {a b la lb : Nat} {x p w : UInt64}
    (hDisj : a + la ≤ b ∨ b + lb ≤ a) (hx : a ≤ x.toNat ∧ x.toNat < a + la)
    (hp : b ≤ p.toNat ∧ p.toNat + w.toNat ≤ b + lb) : ¬ inSpan p w x := fun hIn => by
  unfold inSpan at hIn
  rcases hDisj with hl | hr
  all_goals omega
private theorem peel_withdrawIns {cs cs' : SvmState} {specs : List SerializedAccSpec} {payout : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 9) (hLen : specs.length = 7)
    (hNd : ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false)
    (hOp : cs.mem (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.withdrawInsurance)
    (hAmt : cs.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1) = payout)
    (hDisp : Core.dispatch ACC_MEM_LO cs = .ok () cs') :
    DexOff.size.toNat ≤ (specs[0]'(by omega)).dataLen.toNat ∧
    MktOff.size.toNat ≤ (specs[1]'(by omega)).dataLen.toNat ∧
    accKey cs (accPtr ACC_MEM_LO specs 3) ≠ accKey cs (accPtr ACC_MEM_LO specs 5) ∧
    ∃ r1 r2 r3 : UInt64,
      let s1 := cs.writeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.insurance) r1
      let s2 := s1.writeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalInsurance) r2
      let s3 := s2.writeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) r3
      r1 = cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.insurance) - payout ∧
      r2 = s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalInsurance) - payout ∧
      r3 = s2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) - payout ∧
      CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO specs 6) (accPtr ACC_MEM_LO specs 5)
        (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 3) (accPtr ACC_MEM_LO specs 5) payout
        (s3.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.decimals))
        TAG_DEX_VAULT (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0))
        (s3.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBump)) s3 = .ok () cs' := by
  have hRun := (dispatch_pool_op hv hDisp).2.2.1 hOp
  unfold handleWithdrawInsurance at hRun
  obtain ⟨⟨c0, c1, c2, c3, c4, c5, c6, ix, pid⟩, sU, hUnp, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hSU, _, hEq, _⟩ := unpack7_valid hv hUnp
  subst sU
  simp only [Prod.mk.injEq] at hEq
  rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, _, hSz0, hSz1, hRun⟩ := peel_common_header hv (by omega)
    (hNd ⟨0, by decide⟩) (hNd ⟨1, by decide⟩) hRun
  unfold Market.ptr_insuranceAuth Market.get_insurance Market.sub_insurance
    Dex.sub_totalInsurance Dex.sub_vaultBalance Dex.get_decimals Dex.get_vaultBump at hRun
  obtain ⟨_, sP, hPz, hRun⟩ := (bind_ok_iff ..).mp hRun
  cases pubkeyIsZero_pure hPz
  obtain ⟨-, hRun⟩ := SvmPeel.bind_require_ok hRun
  obtain ⟨-, hRun⟩ := bind_requireKeyEq_ok hRun
  obtain ⟨⟨⟩, sV, hVm, hRun⟩ := (bind_ok_iff ..).mp hRun
  cases checkDexVaultAndMint_pure hVm
  obtain ⟨hNe35, hRun⟩ := bind_requireKeyNe_ok hRun
  svm_symexec hRun 4
  rw [hAmt] at hRun
  obtain ⟨r1, _, h1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, hr1, -, rfl⟩ := (subU64At_ok_iff ..).mp h1
  obtain ⟨r2, _, h2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, hr2, -, rfl⟩ := (subU64At_ok_iff ..).mp h2
  obtain ⟨r3, _, h3, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, hr3, -, rfl⟩ := (subU64At_ok_iff ..).mp h3
  svm_symexec hRun 2
  exact ⟨hSz0, hSz1, hNe35, r1, r2, r3, hr1, hr2, hr3, hRun⟩

/-- VM-level exact readback on `dex` (slot 0), `mkt` (slot 1), `dest` (slot 3), and `vault`
    (slot 5) for compiled `Core.dispatch` Op 9 (`WithdrawInsurance`) under `defaultCpiHandler`. -/
theorem core_withdraw_cs_post {cs cs' : SvmState} {specs : List SerializedAccSpec} {payout : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 9) (hLen : specs.length = 7)
    (hSp : cs.stackSp = STACK_MEM_HI) (hHand : cs.cpiHandler = defaultCpiHandler)
    (hNd : ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false)
    (hTokId : accKey cs (accPtr ACC_MEM_LO specs 6) = splTokenProgId)
    (hOp : cs.mem (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.withdrawInsurance)
    (hAmt : cs.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1) = payout)
    (hDel0 : cs.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 72) = 0)
    (hNonNat : cs.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 109) = 0)
    (hSz3 : 165 ≤ (specs[3]'(by omega)).dataLen.toNat) (hSz4 : 82 ≤ (specs[4]'(by omega)).dataLen.toNat)
    (hSz5 : 165 ≤ (specs[5]'(by omega)).dataLen.toNat) (hDisp : Core.dispatch ACC_MEM_LO cs = .ok () cs') :
    let c0 := accPtr ACC_MEM_LO specs 0
    let c1 := accPtr ACC_MEM_LO specs 1
    let c3 := accPtr ACC_MEM_LO specs 3
    let c5 := accPtr ACC_MEM_LO specs 5
    cs'.readU64 (AccountView.dataPtr c0 + DexOff.totalInsurance) =
      cs.readU64 (AccountView.dataPtr c0 + DexOff.totalInsurance) - payout ∧
    cs'.readU64 (AccountView.dataPtr c0 + DexOff.vaultBalance) =
      cs.readU64 (AccountView.dataPtr c0 + DexOff.vaultBalance) - payout ∧
    cs'.readU64 (AccountView.dataPtr c1 + MktOff.insurance) =
      cs.readU64 (AccountView.dataPtr c1 + MktOff.insurance) - payout ∧
    (∀ x : Ptr, inSpanNat c0 (88 + 136) x → ¬ inSpan (AccountView.dataPtr c0 + DexOff.totalInsurance) 8 x →
      ¬ inSpan (AccountView.dataPtr c0 + DexOff.vaultBalance) 8 x → cs'.mem x = cs.mem x) ∧
    (∀ x : Ptr, inSpanNat c1 (88 + 464) x → ¬ inSpan (AccountView.dataPtr c1 + MktOff.insurance) 8 x →
      cs'.mem x = cs.mem x) ∧
    (splBalance cs' c5 = splBalance cs c5 - payout ∧
      ∀ x : Ptr, inSpanNat c5 (88 + 165) x → ¬ inSpan (AccountView.dataPtr c5 + 64) 8 x →
        cs'.mem x = cs.mem x) ∧
    (splBalance cs' c3 = splBalance cs c3 + payout ∧
      ∀ x : Ptr, inSpanNat c3 (88 + 165) x → ¬ inSpan (AccountView.dataPtr c3 + 64) 8 x →
        cs'.mem x = cs.mem x) := by
  obtain ⟨hSz0, hSz1, hNe35, r1, r2, r3, hr1, hr2, hr3, hRun⟩ := peel_withdrawIns hv hLen hNd hOp hAmt hDisp
  have hSt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hDsz : DexOff.size.toNat = 136 := rfl
  have hMsz : MktOff.size.toNat = 464 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hb (k : Nat) (hk : k < 7) := slot_bounds_flat hv (k := k) (by omega) (hNd ⟨k, hk⟩)
  have ⟨hB0, hB1, hB3, hB4, hB5, hB6⟩ :=
    (⟨hb 0 (by decide), hb 1 (by decide), hb 3 (by decide), hb 4 (by decide),
      hb 5 (by decide), hb 6 (by decide)⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  have hD (i j : Nat) (hi : i < 7) (hj : j < 7) (hne : i ≠ j) :=
    slot_disj_other hv (i := i) (j := j) (by omega) (by omega) hne
  have hD0 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have hD1 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have hD3 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)).toNat = (accPtr ACC_MEM_LO specs 3).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have hD5 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5)).toNat = (accPtr ACC_MEM_LO specs 5).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have hP1 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.insurance).toNat =
      (accPtr ACC_MEM_LO specs 1).toNat + 272 := (u64_add_ofNat_toNat_noWrap (k := 184) (by omega)).trans (by omega)
  have hP0T : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalInsurance).toNat =
      (accPtr ACC_MEM_LO specs 0).toNat + 192 := (u64_add_ofNat_toNat_noWrap (k := 104) (by omega)).trans (by omega)
  have hP0V : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance).toNat =
      (accPtr ACC_MEM_LO specs 0).toNat + 176 := (u64_add_ofNat_toNat_noWrap (k := 88) (by omega)).trans (by omega)
  let s1 := cs.writeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.insurance) r1
  let s2 := s1.writeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalInsurance) r2
  let s3 := s2.writeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) r3
  have hW3 : ∀ x : Ptr, ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.insurance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalInsurance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) 8 x →
      s3.mem x = cs.mem x := fun x hx1 hx2 hx3 => by
    rw [mem_writeU64_outside_span _ _ _ _ (by omega) hx3, mem_writeU64_outside_span _ _ _ _ (by omega) hx2,
      mem_writeU64_outside_span _ _ _ _ (by omega) hx1]
  have hKeepR (k : Nat) (hk : k < 7) (hk0 : k ≠ 0) (hk1 : k ≠ 1) (p w : UInt64)
      (hpLo : (accPtr ACC_MEM_LO specs k).toNat ≤ p.toNat)
      (hpHi : p.toNat + w.toNat ≤ (accPtr ACC_MEM_LO specs k).toNat + (specs[k]'(by omega)).stride.toNat) :
      ∀ x, inSpan p w x → s3.mem x = cs.mem x := fun x hx => by
    unfold inSpan at hx
    exact hW3 x
      (disj_span_out (hD k 1 hk (by decide) hk1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
      (disj_span_out (hD k 0 hk (by decide) hk0) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
      (disj_span_out (hD k 0 hk (by decide) hk0) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
  have hKeepKey (k : Nat) (hk : k < 7) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
      accKey s3 (accPtr ACC_MEM_LO specs k) = accKey cs (accPtr ACC_MEM_LO specs k) := by
    have hBk := hb k hk
    have hK8 : (AccountView.keyPtr (accPtr ACC_MEM_LO specs k)).toNat = (accPtr ACC_MEM_LO specs k).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have : (32 : UInt64).toNat = 32 := rfl
    exact readPubkey_eq_of_memEqRange (by omega) (hKeepR k hk hk0 hk1 _ 32 (by omega) (by omega))
  have hKeepDL (k : Nat) (hk : k < 7) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
      s3.readU64 (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset) = (specs[k]'(by omega)).dataLen := by
    have hBk := hb k hk
    have h80 : (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO specs k).toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
    exact (readU64_eq_of_memEqRange (by omega) (hKeepR k hk hk0 hk1 _ 8 (by omega) (by omega))).trans hBk.2.1
  have hDj53 : spansDisjoint (accPtr ACC_MEM_LO specs 5) 253 (accPtr ACC_MEM_LO specs 3) 253 := by
    have : (253 : UInt64).toNat = 253 := rfl
    exact (hD 5 3 (by decide) (by decide) (by decide)).imp (fun h => by omega) (fun h => by omega)
  have hSeed8 : (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0)).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hSp3 : 449 ≤ s3.stackSp.toNat ∧ s3.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have hs : s3.stackSp = STACK_MEM_HI := hSp
    rw [hs]
    exact ⟨by decide, Nat.le_refl _⟩
  obtain ⟨_, _, _, _, _, _, hBal5, hBal3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _⟩ :=
    SplTokenSpecs.tokenTransferCheckedSigned_general_ok
      (defaultCpiHandler_satisfies_cpiPolicyAgave Pubkey.zero)
      (show s3.cpiHandler = defaultCpiHandler from hHand) hSp3.1 hSp3.2
      hB6.1 (by omega) ((hKeepKey 6 (by decide) (by decide) (by decide)).trans hTokId)
      hB5.1 (by
        rw [hKeepDL 5 (by decide) (by decide) (by decide)]
        omega)
      hB3.1 (by
        rw [hKeepDL 3 (by decide) (by decide) (by decide)]
        omega)
      hB4.1 (by omega) hB5.1 (by omega) (by omega) (by omega)
      (by
        rw [hKeepKey 5 (by decide) (by decide) (by decide), hKeepKey 3 (by decide) (by decide) (by decide)]
        exact fun hEq => hNe35 hEq.symm)
      hDj53 hRun
  have hDelFr : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 64) 8 x →
      cs'.mem x = s3.mem x := by
    have : (4 : UInt64).toNat = 4 := rfl
    have h72D : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 72).toNat =
        (accPtr ACC_MEM_LO specs 5).toNat + 160 := (u64_add_ofNat_toNat_noWrap (k := 72) (by omega)).trans (by omega)
    have h109D : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 109).toNat =
        (accPtr ACC_MEM_LO specs 5).toNat + 197 := (u64_add_ofNat_toNat_noWrap (k := 109) (by omega)).trans (by omega)
    exact splSigned_delZero_frame (show s3.cpiHandler = defaultCpiHandler from hHand)
      hSp3 ⟨by omega, by omega⟩ ((hKeepKey 6 (by decide) (by decide) (by decide)).trans hTokId)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ((readU32_eq_of_memEqRange (by omega)
        (hKeepR 5 (by decide) (by decide) (by decide) _ 4 (by omega) (by omega))).trans hDel0)
      ((readU32_eq_of_memEqRange (by omega)
        (hKeepR 5 (by decide) (by decide) (by decide) _ 4 (by omega) (by omega))).trans hNonNat) hRun
  have h5D : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64).toNat =
      (accPtr ACC_MEM_LO specs 5).toNat + 152 := (u64_add_ofNat_toNat_noWrap (k := 64) (by omega)).trans (by omega)
  have h3D : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 64).toNat =
      (accPtr ACC_MEM_LO specs 3).toNat + 152 := (u64_add_ofNat_toNat_noWrap (k := 64) (by omega)).trans (by omega)
  have hKeep01 (k : Nat) (hk : k < 7) (hk01 : k = 0 ∨ k = 1) (x : Ptr)
      (hx : inSpanNat (accPtr ACC_MEM_LO specs k) (specs[k]'(by omega)).stride.toNat x) : cs'.mem x = s3.mem x := by
    have hBk := hb k hk
    have hDj5 := hD k 5 hk (by decide) (by omega)
    have hDj3 := hD k 3 hk (by decide) (by omega)
    unfold inSpanNat at hx
    exact hDelFr x (by omega) (disj_span_out hDj5 hx ⟨by omega, by omega⟩)
      (disj_span_out hDj3 hx ⟨by omega, by omega⟩)
  have hRd01 (k : Nat) (hk : k < 7) (hk01 : k = 0 ∨ k = 1) (p : Ptr)
      (hLo : (accPtr ACC_MEM_LO specs k).toNat ≤ p.toNat)
      (hHi : p.toNat + 8 ≤ (accPtr ACC_MEM_LO specs k).toNat + (specs[k]'(by omega)).stride.toNat) :
      cs'.readU64 p = s3.readU64 p := by
    have hBk := hb k hk
    exact readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact hKeep01 k hk hk01 x ⟨by omega, by omega⟩
  have hDj01 := hD 0 1 (by decide) (by decide) (by decide)
  have hDisj01 : ∀ {p0 : Ptr}, (p0.toNat = (accPtr ACC_MEM_LO specs 0).toNat + 192 ∨
      p0.toNat = (accPtr ACC_MEM_LO specs 0).toNat + 176) →
      spansDisjoint p0 8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.insurance) 8 := fun hp0 => by
    unfold spansDisjoint
    rcases hDj01 with hl | hr
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hBal5Pre : splBalance s3 (accPtr ACC_MEM_LO specs 5) = splBalance cs (accPtr ACC_MEM_LO specs 5) :=
    show s3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64) = _ from
      readU64_eq_of_memEqRange (by omega) (hKeepR 5 (by decide) (by decide) (by decide) _ 8 (by omega) (by omega))
  have hBal3Pre : splBalance s3 (accPtr ACC_MEM_LO specs 3) = splBalance cs (accPtr ACC_MEM_LO specs 3) :=
    show s3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 64) = _ from
      readU64_eq_of_memEqRange (by omega) (hKeepR 3 (by decide) (by decide) (by decide) _ 8 (by omega) (by omega))
  have hDj53S := hD 5 3 (by decide) (by decide) (by decide)
  have h1 : (1 : UInt64).toNat = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨hBal5Pre ▸ hBal5, fun x hx hN5 => ?_⟩, ⟨hBal3Pre ▸ hBal3, fun x hx hN3 => ?_⟩⟩
  · rw [hRd01 0 (by decide) (Or.inl rfl) _ (by omega) (by omega)]
    dsimp only [s3, s2, s1]
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inl (by omega)),
      SvmState.readU64_writeU64_same, hr2,
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisj01 (Or.inl hP0T)).symm]
  · rw [hRd01 0 (by decide) (Or.inl rfl) _ (by omega) (by omega)]
    dsimp only [s3, s2, s1]
    rw [SvmState.readU64_writeU64_same, hr3,
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisj01 (Or.inr hP0V)).symm]
  · rw [hRd01 1 (by decide) (Or.inr rfl) _ (by omega) (by omega)]
    dsimp only [s3, s2, s1]
    rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisj01 (Or.inr hP0V)),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (hDisj01 (Or.inl hP0T)),
      SvmState.readU64_writeU64_same, hr1]
  · intro x hx hnt hnv
    unfold inSpanNat at hx
    exact (hKeep01 0 (by decide) (Or.inl rfl) x ⟨hx.1, by omega⟩).trans
      (hW3 x (disj_span_out hDj01 ⟨hx.1, by omega⟩ ⟨by omega, by omega⟩) hnt hnv)
  · intro x hx hnm
    unfold inSpanNat at hx
    exact (hKeep01 1 (by decide) (Or.inr rfl) x ⟨hx.1, by omega⟩).trans
      (hW3 x hnm (disj_span_out hDj01.symm ⟨hx.1, by omega⟩ ⟨by omega, by omega⟩)
        (disj_span_out hDj01.symm ⟨hx.1, by omega⟩ ⟨by omega, by omega⟩))
  · unfold inSpanNat at hx
    exact (hDelFr x (by omega) hN5 (disj_span_out hDj53S ⟨hx.1, by omega⟩ ⟨by omega, by omega⟩)).trans
      (hKeepR 5 (by decide) (by decide) (by decide) x 1 (by omega) (by omega) x ⟨Nat.le_refl _, by omega⟩)
  · unfold inSpanNat at hx
    exact (hDelFr x (by omega) (disj_span_out hDj53S.symm ⟨hx.1, by omega⟩ ⟨by omega, by omega⟩) hN3).trans
      (hKeepR 3 (by decide) (by decide) (by decide) x 1 (by omega) (by omega) x ⟨Nat.le_refl _, by omega⟩)

#print axioms core_withdraw_cs_post

end Percolator.Verify.TypedInsDelayedExitDirectReadback

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitDirectReadback."
