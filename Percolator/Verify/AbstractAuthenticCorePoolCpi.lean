import Percolator.Verify.AbstractAuthenticCorePoolVm
import Percolator.Verify.AbstractCorePoolHistory
/-!
Universal derivation of Core's insurance and buffer deposit/withdraw CPI contracts
(`DepositPost`, `WithdrawPost`, `CoreInsDepositAt`, `CoreBufDepositAt`, `CoreWithdrawAt`)
directly from `AuthenticCpi w hCpi` (`calleeLinkedProgramCpiHandler w.progId Core.dispatch
defaultCpiHandler`) for EVERY well-formed CPI invocation (`WellFormedCorePoolCpi`).
-/
namespace Percolator.Verify.AbstractAuthenticCorePoolCpi
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractInsuranceSpecs
open Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCorePoolHelpers
open Percolator.Verify.AbstractAuthenticCorePoolVm Percolator.Verify.TypedInsCpiNonVacuity
open Percolator.Verify.AbstractCorePoolHistory
/-- Non-aliasing and no-wrap geometry for a Core pool CPI invocation around market slot 1. -/
def WellFormedCorePoolCpi (mem : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  inv.dataPtr.toNat + 9 ≤ 2 ^ 64 ∧
  ∀ mi, cpiMetaInfo mem inv 1 = some mi →
    mi.dataPtr.toNat + mi.dataLen.toNat ≤ 2 ^ 64 ∧
    spansDisjoint mi.lamportsPtr 8 mi.dataPtr mi.dataLen ∧
    ∀ info ∈ inv.infos, info ≠ mi →
      spansDisjoint info.dataPtr info.dataLen mi.dataPtr mi.dataLen ∧
      spansDisjoint info.ownerPtr 32 mi.dataPtr mi.dataLen ∧
      spansDisjoint info.lamportsPtr 8 mi.dataPtr mi.dataLen ∧
      spansDisjoint (info.lamportsPtr + 8) 8 mi.dataPtr mi.dataLen ∧
      spansDisjoint (info.infoPtr + 16) 8 mi.dataPtr mi.dataLen
theorem findKeyIdx_some_of_mem {k : Pubkey} : ∀ {ks : List Pubkey}, k ∈ ks →
    ∃ j, findKeyIdx k ks = some j
  | [], h => absurd h List.not_mem_nil
  | x :: xs, h => by
    by_cases hxk : x == k
    · exact ⟨0, by simp [findKeyIdx, hxk]⟩
    · have hne : k ≠ x := fun heq => hxk (beq_iff_eq.mpr heq.symm)
      obtain ⟨j, hj⟩ := findKeyIdx_some_of_mem ((List.mem_cons.mp h).resolve_left hne)
      exact ⟨j + 1, by simp [findKeyIdx, hxk, hj]⟩
theorem resolved_ne_of_nonDup_gt {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} (hRes : resolveCpiInfos mem inv = some resolved)
    {i j : Nat} (hj : j < resolved.length) (hij : i < j)
    (hNd : ((cpiCalleeAccSpecs mem inv)[j]'(by rw [cpiCalleeAccSpecs_length hRes]
                                               exact hj)).isDup = false) :
    resolved[j]'hj ≠ resolved[i]'(Nat.lt_trans hij hj) := by
  intro heq
  simp only [cpiCalleeAccSpecs, hRes] at hNd
  rw [cpiCalleeAccSpecsOf_getElem mem inv resolved hj] at hNd
  obtain ⟨idx, hIdx⟩ := findKeyIdx_some_of_mem (k := cpiInfoKey mem (resolved[j]'hj))
    (ks := List.take j (resolved.map (cpiInfoKey mem)))
    (heq ▸ List.mem_take_iff_getElem.mpr ⟨i, by simp
                                                omega, by simp⟩)
  simp [hIdx] at hNd
theorem resolved_at_1 {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} {mi : CpiAccountInfo}
    (hRes : resolveCpiInfos mem inv = some resolved) (h1 : 1 < resolved.length)
    (hMi : cpiMetaInfo mem inv 1 = some mi) : resolved[1]'h1 = mi := by
  have hLen := resolveCpiInfos_length hRes
  have hML := decodeCpiMetas_length mem inv.metasPtr inv.metasLen.toNat
  have hm : 1 < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length := by omega
  have hGe := resolveCpiInfos_getElem hRes hm h1
  unfold cpiMetaInfo at hMi
  rw [List.getElem?_eq_getElem hm, Option.bind_some] at hMi
  exact Option.some.inj (hGe.symm.trans hMi)
theorem span_not_mem {a b la lb : UInt64} {k : Nat}
    (hd : spansDisjoint a la b lb) (hk : k < lb.toNat) (hbNW : b.toNat + lb.toNat ≤ 2 ^ 64) :
    ¬ inSpanNat a la.toNat (b + UInt64.ofNat k) := fun hIn => by
  unfold spansDisjoint at hd
  unfold inSpanNat at hIn
  rw [u64_add_ofNat_toNat_noWrap (by omega)] at hIn
  omega
theorem span_not_inSpan {a b lb : UInt64} {k : Nat}
    (hd : spansDisjoint a 8 b lb) (hk : k < lb.toNat) (hbNW : b.toNat + lb.toNat ≤ 2 ^ 64) :
    ¬ inSpan a 8 (b + UInt64.ofNat k) := span_not_mem hd hk hbNW
private theorem commit_slot1_reads {pid : Pubkey} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {cs : SvmState} (cs' : SvmState) {resolved : List CpiAccountInfo} {mi : CpiAccountInfo}
    (hM : marshalCpiCalleeState pid mem inv = some cs)
    (hRes : resolveCpiInfos mem inv = some resolved) (hMi : cpiMetaInfo mem inv 1 = some mi)
    (hProg : isProgInv pid mem inv) (hDl : inv.dataLen = 9) (hSz : MktOff.size.toNat ≤ mi.dataLen.toNat)
    (hWf : WellFormedCorePoolCpi mem inv) (hLen : 7 ≤ (cpiCalleeAccSpecs mem inv).length)
    (hNd1 : ((cpiCalleeAccSpecs mem inv)[1]'(by omega)).isDup = false)
    (hW1 : ((cpiCalleeAccSpecs mem inv)[1]'(by omega)).isWritable ≠ 0)
    (hO1 : ((cpiCalleeAccSpecs mem inv)[1]'(by omega)).owner =
      readPubkey cs (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + 9))
    {mData off v : UInt64} (hmD : mData = AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1))
    (hB : cs'.readU64 (mData + off) = v)
    (hFr : cs'.readU64 (mData + MktOff.insFronted) = cs.readU64 (mData + MktOff.insFronted))
    (hSt : cs'.mem (mData + MktOff.status) = cs.mem (mData + MktOff.status))
    (hOffB : off.toNat + 8 ≤ MktOff.size.toNat) :
    cs.readU64 (mData + off) = memReadU64 mem (mi.dataPtr + off) ∧
    memReadU64 (commitCpiCalleeWritable mem inv cs') (mi.dataPtr + off) = v ∧
    memReadU64 (commitCpiCalleeWritable mem inv cs') (mi.dataPtr + MktOff.insFronted) =
      memReadU64 mem (mi.dataPtr + MktOff.insFronted) ∧
    commitCpiCalleeWritable mem inv cs' (mi.dataPtr + MktOff.status) = mem (mi.dataPtr + MktOff.status) := by
  subst hmD
  have hResLen : 7 ≤ resolved.length := (cpiCalleeAccSpecs_length hRes) ▸ hLen
  obtain rfl := resolved_at_1 hRes (Nat.lt_of_lt_of_le (by decide) hResLen) hMi
  have hSpec1 : (cpiCalleeAccSpecs mem inv)[1]'(by omega) = cpiCalleeAccSpec mem inv (resolved[1]'(by omega)) := by
    simp only [cpiCalleeAccSpecs, hRes] at hNd1 ⊢
    exact cpiCalleeAccSpecsOf_nonDup_eq mem inv resolved (by omega) hNd1
  have hAllowW : cpiMetaAllowsWrite mem inv (resolved[1]'(by omega)) = true := by
    simpa [hSpec1, cpiCalleeAccSpec] using hW1
  have hOwnEq : memEq32 mem (resolved[1]'(by omega)).ownerPtr inv.progKeyPtr = true := by
    rw [hSpec1, ← hDl, marshalCpiCalleeState_progId hM] at hO1
    exact (memEq32_iff_memReadPubkey ..).mpr (hO1.trans (by
      rw [memReadPubkey, hProg.1, hProg.2.1, hProg.2.2.1, hProg.2.2.2]))
  obtain ⟨hMiNW, hSelfLam, hOther⟩ := hWf.2 _ hMi
  have hb1 := nonDup_slot_bounds (marshalCpiCalleeState_valid_input hM) (k := 1) (by omega) hNd1
  simp only [hb1.2.2.1, hSpec1, cpiCalleeAccSpec] at hb1
  have hMD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) (by omega)
  have hLat := fun (k : Nat) (hk : k < (resolved[1]'(by omega)).dataLen.toNat) (j : Nat) (hj : j < resolved.length)
      (h1j : 1 < j) (hNdj : ((cpiCalleeAccSpecs mem inv)[j]'(cpiCalleeAccSpecs_length hRes ▸ hj)).isDup = false) =>
    have hd := hOther (resolved[j]'hj) (resolveCpiInfos_mem_subset hRes _ (List.getElem_mem hj))
      (resolved_ne_of_nonDup_gt hRes hj h1j hNdj)
    And.intro (span_not_mem hd.2.1 hk hMiNW) (And.intro (span_not_mem hd.2.2.2.2 hk hMiNW) (And.intro
      (span_not_mem hd.2.2.2.1 hk hMiNW) (And.intro (span_not_mem hd.1 hk hMiNW) (span_not_mem hd.2.2.1 hk hMiNW))))
  have hU (o : UInt64) (ho : o.toNat + 8 ≤ MktOff.size.toNat) :
      cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) + o) =
        memReadU64 mem ((resolved[1]'(by omega)).dataPtr + o) ∧
      memReadU64 (commitCpiCalleeWritable mem inv cs') ((resolved[1]'(by omega)).dataPtr + o) =
        cs'.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 1) + o) := by
    have hPre := marshalCpiCalleeState_data_u64 hM hRes (k := 1) (by omega) hNd1 (off := o.toNat) (by omega) (by omega)
    have hPost := commitCpiCalleeWritable_data_u64 mem inv cs' hRes (i := 1) (by omega) hNd1
      (off := o.toNat) hAllowW hOwnEq hMiNW (by omega) (by omega)
      (fun k hk => span_not_mem hSelfLam (by omega) hMiNW)
      (fun j hj h1j hNdj _ k hk => hLat (o.toNat + k) (by omega) j hj h1j hNdj)
    rw [UInt64.ofNat_toNat] at hPre hPost
    exact ⟨hPre, hPost⟩
  have hStB : MktOff.status.toNat < MktOff.size.toNat := by decide
  have hPreSt := marshalCpiCalleeState_data_byte hM hRes (k := 1) (by omega) hNd1
    (off := MktOff.status.toNat) (by omega)
  have hPostSt := commitCpiCalleeWritable_data_byte mem inv cs' hRes (i := 1) (by omega) hNd1
    (off := MktOff.status.toNat) hAllowW hOwnEq hMiNW (by omega) (span_not_mem hSelfLam (by omega) hMiNW)
    (fun j hj h1j hNdj _ => hLat MktOff.status.toNat (by omega) j hj h1j hNdj)
  exact ⟨(hU off hOffB).1, (hU off hOffB).2.trans hB, ((hU _ (by decide)).2.trans hFr).trans (hU _ (by decide)).1,
    (hPostSt.trans hSt).trans hPreSt⟩
private theorem authentic_pool_gen {w : TypedWorld} {hCpi : VerifyCpiHandler}
    (hAuth : AuthenticCpi w hCpi) {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hWf : WellFormedCorePoolCpi mem inv) (isWithdraw isBuf : Bool) (prop : UInt64 → UInt8) (mi : CpiAccountInfo)
    (hCall : hCpi mem inv = (0, prop)) (hProg : isProgInv w.progId mem inv) (hDl : inv.dataLen = 9)
    (hOp : mem inv.dataPtr = if isWithdraw then (if isBuf then IxOp.withdrawBuffer else IxOp.withdrawInsurance)
      else (if isBuf then IxOp.depositBuffer else IxOp.depositInsurance))
    (hMi : cpiMetaInfo mem inv 1 = some mi) (hSz : MktOff.size.toNat ≤ mi.dataLen.toNat) :
    let off := if isBuf then MktOff.buffer else MktOff.insurance
    let amt := memReadU64 mem (inv.dataPtr + 1)
    let cash := memReadU64 mem (mi.dataPtr + off)
    (if isWithdraw then amt.toNat ≤ cash.toNat else cash.toNat + amt.toNat < 2 ^ 64) ∧
    memReadU64 prop (mi.dataPtr + off) = (if isWithdraw then cash - amt else cash + amt) ∧
    memReadU64 prop (mi.dataPtr + MktOff.insFronted) = memReadU64 mem (mi.dataPtr + MktOff.insFronted) ∧
    prop (mi.dataPtr + MktOff.status) = mem (mi.dataPtr + MktOff.status) := by
  rw [hAuth] at hCall
  obtain ⟨cs, cs', hM, hv, hDisp, rfl⟩ := calleeLinkedProgramCpiHandler_callee_ok _ _ _ _ _ _ hProg hCall
  obtain ⟨-, resolved, hRes, -, -⟩ := calleeLinkedProgramCpiHandler_callee_ok_resolved _ _ _ _ _ _ hProg hCall
  have hIx0 := marshalCpiCalleeState_ix_byte hM (off := 0) (hDl ▸ by decide)
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, u64_add_0] at hIx0
  have hSp := (marshalCpiCalleeState_fields hM).2.2.1
  obtain ⟨hD1, hD2, hD3, hD4⟩ := dispatch_pool_op (hDl ▸ hv) hDisp
  cases isWithdraw
  all_goals cases isBuf
  all_goals
    first
    | have hP := deposit_vm_post (isBuf := false) (hDl ▸ hv) hSp (hD1 (hIx0.trans hOp))
    | have hP := deposit_vm_post (isBuf := true) (hDl ▸ hv) hSp (hD2 (hIx0.trans hOp))
    | have hP := withdraw_vm_post (isBuf := false) (hDl ▸ hv) hSp (hD3 (hIx0.trans hOp))
    | have hP := withdraw_vm_post (isBuf := true) (hDl ▸ hv) hSp (hD4 (hIx0.trans hOp))
    obtain ⟨hLen, hNd1, hW1, hO1, hA, hB, hFr, hSt⟩ := hP
    obtain ⟨hC, hPost, hFrM, hStM⟩ :=
      commit_slot1_reads cs' hM hRes hMi hProg hDl hSz hWf hLen hNd1 hW1 hO1 rfl hB hFr hSt (by decide)
    rw [marshal_ix_u64_at1 hM hDl hWf.1, hC] at hA hPost
    exact ⟨hA, hPost, hFrM, hStM⟩
/-- Universal insurance deposit CPI contract derived directly from `AuthenticCpi`. -/
theorem authenticCpi_coreInsDepositAt {w : TypedWorld} {hCpi : VerifyCpiHandler}
    (hAuth : AuthenticCpi w hCpi) {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hWf : WellFormedCorePoolCpi mem inv) : CoreInsDepositAt w.progId hCpi mem inv :=
  authentic_pool_gen hAuth hWf false false
/-- Universal buffer deposit CPI contract derived directly from `AuthenticCpi`. -/
theorem authenticCpi_coreBufDepositAt {w : TypedWorld} {hCpi : VerifyCpiHandler}
    (hAuth : AuthenticCpi w hCpi) {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hWf : WellFormedCorePoolCpi mem inv) : CoreBufDepositAt w.progId hCpi mem inv :=
  authentic_pool_gen hAuth hWf false true
/-- Universal insurance withdraw CPI contract derived directly from `AuthenticCpi`. -/
theorem authenticCpi_coreWithdrawAt_ins {w : TypedWorld} {hCpi : VerifyCpiHandler}
    (hAuth : AuthenticCpi w hCpi) {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hWf : WellFormedCorePoolCpi mem inv) :
    CoreWithdrawAt w.progId hCpi IxOp.withdrawInsurance MktOff.insurance mem inv :=
  authentic_pool_gen hAuth hWf true false
/-- Universal buffer withdraw CPI contract derived directly from `AuthenticCpi`. -/
theorem authenticCpi_coreWithdrawAt_buf {w : TypedWorld} {hCpi : VerifyCpiHandler}
    (hAuth : AuthenticCpi w hCpi) {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hWf : WellFormedCorePoolCpi mem inv) :
    CoreWithdrawAt w.progId hCpi IxOp.withdrawBuffer MktOff.buffer mem inv :=
  authentic_pool_gen hAuth hWf true true
end Percolator.Verify.AbstractAuthenticCorePoolCpi
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticCorePoolCpi."
