import Percolator.Verify.AbstractVaultWithdrawFullD
namespace Percolator.Verify.AbstractVaultWithdrawFull
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub)
open Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal
open Percolator.Verify.AbstractVaultWithdrawMarket
theorem clock_pre_hyps {s : SvmState} (room : StackRoom s 48) (align : s.stackSp.toNat % 8 = 0) :
    ((40 : UInt64) + 7 &&& 18446744073709551608) = 40 ∧
    (s.stackSp - 40).toNat = s.stackSp.toNat - 40 ∧
    StackRoom s ((40 : UInt64) + 7 &&& 18446744073709551608).toNat ∧
    s.stackSp - ((40 : UInt64) + 7 &&& 18446744073709551608) ≠ 0 ∧
    (s.stackSp - ((40 : UInt64) + 7 &&& 18446744073709551608)).toNat % 8 = 0 ∧
    (s.stackSp - ((40 : UInt64) + 7 &&& 18446744073709551608)).toNat + 40 ≤ STACK_MEM_HI.toNat := by
  rw [show ((40 : UInt64) + 7 &&& 18446744073709551608) = 40 from by decide]
  have e40n : (40 : UInt64).toNat = 40 := rfl
  have r1 := room.1
  have r2 := room.2
  have s40 : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 :=
    u64_sub_toNat_noWrap (a := s.stackSp) (b := 40) (by omega)
  exact ⟨rfl, s40, room.mono (by decide),
    fun h0 => absurd (s40 ▸ congrArg UInt64.toNat h0 : s.stackSp.toNat - 40 = 0) (by omega), by omega, by omega⟩
private theorem reqNavTail_ok (r : ReqAccs) (mkts : List AccountView) (ix : LeanSVM.ByteSlice)
    (s0 w : SvmState) (hw : MemStackOr s0 w (fun _ => False)) (p0 : Plain s0 w)
    (room : StackRoom w 300) (lay : ReqLay r ix mkts) (hr1 : s0.readU64 (ix.ptr + 1) > 0)
    (hr2 : s0.readU64 (ix.ptr + 1) ≤ s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares))
    (rh : ReqHyp r ix s0) (fh : FreshHypN r.vault r.vaultPfl r.percProg r.percProg mkts s0.slot 2 w) :
    ∃ s1, reqNavTail r (trailStartOf mkts) (UInt64.ofNat mkts.length) s0.slot (s0.readU64 (ix.ptr + 1))
        (s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares))
        (s0.slot + s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots)) w = .ok () s1 ∧
      ReqPost r ix s0 s1 := by
  refine mk_mCtx_cps (trailStartOf mkts) (AccountView.keyPtr r.percProg) (UInt64.ofNat mkts.length) _
    (room.mono (by omega)) fun t3 ls3 hsp3 hmCtx hc0 hc8 hc16 => ?_
  have r2 := room.2
  have r1 := room.1
  have fh3 := fh.local_frame ls3 lay.mV lay.mP lay.mHp lay.mHg lay.mHg lay.mM lay.mMD
  let totCap := s0.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.capital) +
    s0.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.totalLockedMm)
  obtain ⟨t4, hnav, ls4⟩ := loadFreshPvNav_ok lay.mV lay.mP lay.mHp lay.mHg lay.mM lay.mMD
    (by omega) (hsp3 ▸ Nat.le_refl _) (ls3.step.room_after (room.mono (by omega))) hc0 hc8 hc16 fh3
  rw [rd64_sub (off := PflOff.capital) (hw.trans_same ls3.frame) lay.mP av_false (by decide),
    rd64_sub (off := PflOff.totalLockedMm) (hw.trans_same ls3.frame) lay.mP av_false (by decide)] at hnav
  have ls34 := ls3.trans ls4
  let expCapPay := UInt64.ofNat (floorMulDiv (s0.readU64 (ix.ptr + 1)).toNat totCap.toNat
    (s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares)).toNat)
  have hCapStep : ∃ t5, LocalStackRun 8 t4 t5 ∧ ∀ k : UInt64 → SolanaM Unit,
      (if totCap == 0 then pure 0 >>= k else LeanSVM.Math.mulDiv64 (s0.readU64 (ix.ptr + 1)) totCap
        (s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares)) >>= k) t4 = k expCapPay t5 := by
    by_cases hzc : (totCap == 0) = true
    · refine ⟨t4, LocalStackRun.refl t4 8, fun k => ?_⟩
      simp only [expCapPay, beq_iff_eq.mp hzc, UInt64.toNat_zero, floorMulDiv, Nat.mul_zero, Nat.zero_div]
      rfl
    · have bnd : floorMulDiv (s0.readU64 (ix.ptr + 1)).toNat totCap.toNat
          (s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares)).toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (floorMulDiv_le_right _ _ _ (UInt64.le_iff_toNat_le.mp hr2)) totCap.toNat_lt
      obtain ⟨cp, t5, hcp, vcp, ls5⟩ := mulDiv64_local
        (fun h0 => absurd (h0 ▸ UInt64.lt_of_lt_of_le hr1 hr2) (by decide)) bnd
        (ls34.step.room_after (room.mono (by omega)))
      exact ⟨t5, ls5, fun k => by
        simp only [Bool.eq_false_iff.mpr hzc, Bool.false_eq_true, ↓reduceIte]
        rw [bind_okV hcp, UInt64.toNat_inj.mp (vcp.trans (u64_ofNat_toNat_lt bnd).symm)]⟩
  obtain ⟨t5, ls5, hcp⟩ := hCapStep
  have hw5 := hw.trans_same (ls34.trans ls5).frame
  obtain ⟨s1, hs1, hpost⟩ := reqCommit_ok r s0 t5 _ expCapPay _ lay
    (rd8_sub (sz := 88) hw5 lay.mHv av_false (off := ABI.accIsWritableOffset) (by decide))
    (rd64_sub (off := PvOff.totalPendingShares) hw5 lay.mV av_false (by decide))
    rfl rfl rfl hw5 (p0.trans (ls34.trans ls5).plain) rh
  exact ⟨s1, (bind_okV hnav).trans ((hcp _).trans hs1), hpost⟩
theorem handleRequestWithdrawVault_exists (input : Ptr) (r : ReqAccs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hdr : ReqHdr (11 - 6 + UInt64.ofNat mkts.length) input r ix progId s)
    (room : StackRoom s 400) (align : s.stackSp.toNat % 8 = 0)
    (lay : ReqLay r ix mkts) (rh : ReqHyp r ix s)
    (fh : FreshHypN r.vault r.vaultPfl r.percProg r.percProg mkts s.slot 2 s) :
    ∃ s1, handleRequestWithdrawVault input s = .ok () s1 ∧ ReqPost r ix s s1 := by
  rw [req_split]
  obtain ⟨hp, c1, c2, c3, c4, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14,
    g15, g16, g17, g18⟩ := hdr
  obtain ⟨e40, s40, q1, q2, q3, q4⟩ := clock_pre_hyps (room.mono (by omega)) align
  unfold reqPre
  repeat
    svm_fwd_step using [fwd_of_eq hp, fwd_of_eq c1, fwd_of_eq c2, fwd_of_eq c3, fwd_of_eq c4]
  rename_i fmA rc w cert pAll pRc pSp pSlot pEp pEpoch pLs pTs fm1 fm
  have hF : MemStackOr s w (fun _ => False) := fm.weaken fun x hx => by simp at hx
  rw [show w.readU64 (s.stackSp - ((40 : UInt64) + 7 &&& 18446744073709551608) + 0) = s.slot from by
    rw [UInt64.add_zero, pSlot]]
  have rw' : StackRoom w 300 := by
    unfold StackRoom at room ⊢
    rw [pSp, e40, s40]
    omega
  have pS : Plain s w := Plain.trans ⟨_, _, rfl⟩ (PlainM.sysClock _ _ rc w (Nat.zero_le _) cert.run).1
  have fhW := fh.mem_frame hF lay.mV lay.mP lay.mHp lay.mHg lay.mHg lay.mM lay.mMD
    av_false av_false av_false av_false av_false (fun _ _ => av_false) (fun _ _ => av_false)
  have hmkt := mktStart_eval fhW.mktsLen fhW.mktsAt
  unfold reqNav
  refine seq_ld rfl ?_
  rw [rd64_sub hF lay.mV av_false (off := PvOff.withdrawDelaySlots) (by decide)]
  refine seq_add rh.fitUnlock ?_
  rw [UInt64.add_comm (11 - 6) _, show UInt64.ofNat mkts.length + (11 - 6) - 5 = _ from UInt64.add_sub_cancel _ 5]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at g17
  have tailOk := reqNavTail_ok r mkts ix s w hF pS rw' lay g17.1.1.1 (UInt64.le_trans g17.1.1.2 g17.1.2) rh fhW
  cases mkts with
  | nil =>
    exact seq_pure tailOk
  | cons m0 rest =>
    simp only [u64_ofNat_pos_cons fhW.mktsLen, ↓reduceIte] at hmkt ⊢
    exact seq_ld hmkt tailOk
/-- Path 1 Step 1 specialization: constructive `handleRequestWithdrawVault` when `withdrawDelaySlots > 0`. -/
theorem handleRequestWithdrawVault_delayed_exists (input : Ptr) (r : ReqAccs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (_hDelay : s.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) > 0)
    (hdr : ReqHdr (11 - 6 + UInt64.ofNat mkts.length) input r ix progId s)
    (room : StackRoom s 400) (align : s.stackSp.toNat % 8 = 0)
    (lay : ReqLay r ix mkts) (rh : ReqHyp r ix s)
    (fh : FreshHypN r.vault r.vaultPfl r.percProg r.percProg mkts s.slot 2 s) :
    ∃ s1, handleRequestWithdrawVault input s = .ok () s1 ∧ ReqPost r ix s s1 :=
  handleRequestWithdrawVault_exists input r mkts ix progId s hdr room align lay rh fh
/-! ### 4. Generalized `cpiVaultTransfer7` for `0 ≤ k ≤ 8` Trailing Markets -/
/-- Trailing read-only CPI meta entries (`isWritable = 0`, `isSigner = 0`) for market accounts. -/
def trailEntries (mkts : List AccountView) : List MetaEntry :=
  mkts.map fun m => (m, 0, 0)
/-- CPI meta entries of `cpiVaultTransfer7` with `mkts` trailing read-only markets. -/
def vtEntriesTrail (dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView)
    (mkts : List AccountView) : List MetaEntry :=
  vtEntries dex vaultPfl pda tokAcc mint dexVault tokProg ++ trailEntries mkts
/-- CPI account views of `cpiVaultTransfer7` with `mkts` trailing markets. -/
def vtViewsTrail (dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView)
    (mkts : List AccountView) : List AccountView :=
  [dex, vaultPfl, pda, tokAcc, mint, dexVault, tokProg] ++ mkts
/-- CPI buffer layout of `cpiVaultTransfer7` with `mkts` trailing markets (`buf + 40` metas, `buf + 280` infos). -/
def vtLayoutTrail (buf : Ptr) (dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView)
    (mkts : List AccountView) : CpiBufLayout :=
  ⟨buf, buf + 40, buf + 280, vtEntriesTrail dex vaultPfl pda tokAcc mint dexVault tokProg mkts,
    vtViewsTrail dex vaultPfl pda tokAcc mint dexVault tokProg mkts, buf + 1136 + 56, 1⟩
/-- Marshalled `WithdrawCollateral` layout at caller state `s` with `mkts` trailing markets. -/
abbrev VLTrail (s : SvmState) (dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView)
    (mkts : List AccountView) : CpiBufLayout :=
  vtLayoutTrail (s.stackSp - 1208) dex vaultPfl pda tokAcc mint dexVault tokProg mkts
/-- Account geometry of the seven CPI accounts plus `mkts` trailing markets at the caller state. -/
structure VtGeomTrail (s : SvmState) (dex vaultPfl pda destTok mint dexVault tokProg : AccountView)
    (mkts : List AccountView) : Prop where
  span : ∀ a ∈ vtViewsTrail dex vaultPfl pda destTok mint dexVault tokProg mkts,
    a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  lenMax : ∀ a ∈ [vaultPfl, destTok, dexVault], s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN
  pFit : PflOff.size.toNat ≤ (s.readU64 (vaultPfl + ABI.accDataLenOffset)).toNat
  dFit : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (s.readU64 (destTok + ABI.accDataLenOffset)).toNat
  vFit : SPL_TOKEN_AMOUNT_OFF.toNat + 8 ≤ (s.readU64 (dexVault + ABI.accDataLenOffset)).toNat
/-- Core's `WithdrawCollateral` contract for `[7] ++ amount_le` with `7 + k` (`0 ≤ k ≤ 8`) accounts:
    the callee succeeds with a committed-safe proposal that credits `destTok`, debits `dexVault` by `amount`,
    and leaves `vaultPfl` satisfying the post-withdraw exit-gate words. -/
def CoreVaultWithdrawTrailPaymentContract (s : SvmState)
    (percProg dex vaultPfl pda destTok mint dexVault tokProg : AccountView)
    (mkts : List AccountView) (amount : UInt64) : Prop :=
  Payment GateWords s percProg vaultPfl destTok dexVault
    (VLTrail s dex vaultPfl pda destTok mint dexVault tokProg mkts) amount
def MemOnly (s t : SvmState) : Prop := ∃ m, t = { s with mem := m }
theorem MemOnly.refl (s : SvmState) : MemOnly s s := ⟨s.mem, rfl⟩
theorem MemOnly.trans {s t u : SvmState} (h1 : MemOnly s t) (h2 : MemOnly t u) : MemOnly s u := by
  obtain ⟨m1, rfl⟩ := h1
  obtain ⟨m2, rfl⟩ := h2
  exact ⟨m2, rfl⟩
theorem MemOnly.cfg {s t : SvmState} (h : MemOnly s t) : CfgKept s t := by
  obtain ⟨_, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩
theorem writeMetasList_memOnly (p : Ptr) (es : List MetaEntry) {s t : SvmState}
    (h : writeMetasList p es s = .ok () t) : MemOnly s t := by
  induction es generalizing p s with
  | nil =>
    cases h
    exact MemOnly.refl _
  | cons _ _ ih =>
    obtain ⟨_, u, head, tail⟩ := (bind_ok_iff ..).mp h
    cases head
    exact .trans ⟨_, rfl⟩ (ih (p + 16) tail)
theorem writeInfosList_memOnly (p : Ptr) (vs : List AccountView) {s t : SvmState}
    (h : writeInfosList p vs s = .ok () t) : MemOnly s t := by
  induction vs generalizing p s with
  | nil =>
    cases h
    exact MemOnly.refl _
  | cons _ _ ih =>
    obtain ⟨_, u, head, tail⟩ := (bind_ok_iff ..).mp h
    cases head
    exact .trans ⟨_, rfl⟩ (ih (p + 56) tail)
private theorem expectedCpiMetasList_append (es1 es2 : List MetaEntry) :
    expectedCpiMetasList (es1 ++ es2) = expectedCpiMetasList es1 ++ expectedCpiMetasList es2 := by
  induction es1 with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨_, _, _⟩
    simp only [List.cons_append, expectedCpiMetasList]
    exact congrArg _ ih
private theorem ptr_step_mul (p : Ptr) (d k : Nat) :
    p + UInt64.ofNat d + UInt64.ofNat (d * k) = p + UInt64.ofNat (d * (k + 1)) := by
  rw [u64_add_assoc]
  congr 1
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.add_mod_mod, Nat.mod_add_mod]
  rw [Nat.mul_succ, Nat.add_comm]
private theorem expectedCpiInfosList_append (s : SvmState) (p : Ptr) (vs1 vs2 : List AccountView) :
    expectedCpiInfosList s p (vs1 ++ vs2) =
      expectedCpiInfosList s p vs1 ++ expectedCpiInfosList s (p + UInt64.ofNat (56 * vs1.length)) vs2 := by
  induction vs1 generalizing p with
  | nil => simp [expectedCpiInfosList]
  | cons a rest ih =>
    simp only [List.cons_append, expectedCpiInfosList, List.length_cons]
    congr 1
    rw [ih (p + 56), show (56 : Ptr) = UInt64.ofNat 56 from rfl, ptr_step_mul]
private theorem decodeCpiMetas_add (mem : Ptr → UInt8) (p : Ptr) (a b : Nat) :
    decodeCpiMetas mem p (a + b) =
      decodeCpiMetas mem p a ++ decodeCpiMetas mem (p + UInt64.ofNat (16 * a)) b := by
  induction a generalizing p with
  | zero => simp [decodeCpiMetas]
  | succ k ih =>
    rw [Nat.succ_add, decodeCpiMetas, decodeCpiMetas, List.cons_append]
    congr 1
    rw [ih (p + 16), show (16 : Ptr) = UInt64.ofNat 16 from rfl, ptr_step_mul]
private theorem decodeCpiInfos_add (mem : Ptr → UInt8) (p : Ptr) (a b : Nat) :
    decodeCpiInfos mem p (a + b) =
      decodeCpiInfos mem p a ++ decodeCpiInfos mem (p + UInt64.ofNat (56 * a)) b := by
  induction a generalizing p with
  | zero => simp [decodeCpiInfos]
  | succ k ih =>
    rw [Nat.succ_add, decodeCpiInfos, decodeCpiInfos, List.cons_append]
    congr 1
    rw [ih (p + 56), show (56 : Ptr) = UInt64.ofNat 56 from rfl, ptr_step_mul]
theorem MetasReady.append_slices {t : SvmState} {p : Ptr} {es1 es2 : List MetaEntry}
    (h1 : MetasReady t p es1) (h2 : MetasReady t (p + UInt64.ofNat (16 * es1.length)) es2)
    (hFit : p.toNat + 16 * (es1 ++ es2).length ≤ STACK_MEM_HI.toNat) : MetasReady t p (es1 ++ es2) := by
  refine ⟨hFit, ?_⟩
  rw [List.length_append, decodeCpiMetas_add, h1.2, h2.2, expectedCpiMetasList_append]
theorem InfosReady.append_slices {s t : SvmState} {p : Ptr} {vs1 vs2 : List AccountView}
    (h1 : InfosReady s t p vs1) (h2 : InfosReady s t (p + UInt64.ofNat (56 * vs1.length)) vs2)
    (hFit : p.toNat + 56 * (vs1 ++ vs2).length ≤ STACK_MEM_HI.toNat) : InfosReady s t p (vs1 ++ vs2) := by
  refine ⟨hFit, ?_⟩
  rw [List.length_append, decodeCpiInfos_add, h1.2, h2.2, expectedCpiInfosList_append]
theorem cpiScratchFrame_of_memOnly {buf sp : Ptr} {s s1 s2 : SvmState}
    (sc : CpiScratchFrame buf sp s s1) (hm : MemOnly s1 s2)
    (hout : ∀ x : Ptr, x.toNat < buf.toNat ∨ sp.toNat ≤ x.toNat → s2.mem x = s1.mem x) :
    CpiScratchFrame buf sp s s2 := by
  obtain ⟨m, rfl⟩ := hm
  exact ⟨sc.sp, sc.handler, sc.caller, sc.txAlloc, sc.slot, sc.trace, sc.privileges,
    fun x hx => (hout x hx).trans (sc.outside x hx)⟩
theorem u64_add_mul_toNat {b i d : Ptr} (h : b.toNat + d.toNat * i.toNat < 2 ^ 64) :
    (b + i * d).toNat = b.toNat + d.toNat * i.toNat := by
  have hc : i.toNat * d.toNat = d.toNat * i.toNat := Nat.mul_comm _ _
  have hm : (i * d).toNat = d.toNat * i.toNat := by
    rw [UInt64.toNat_mul, hc, Nat.mod_eq_of_lt (by omega)]
  rw [u64_add_toNat_noWrap (by omega), hm]
end Percolator.Verify.AbstractVaultWithdrawFull
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultWithdrawFull."
