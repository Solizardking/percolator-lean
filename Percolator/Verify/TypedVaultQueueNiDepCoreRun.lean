import Percolator.Verify.TypedVaultDepositNavPost
import Percolator.Verify.TypedVaultQueueNiDepCore
import LeanSVM.Verify.Hygiene

/-! # Generic Core Op 6 Execution and Two-Stage Memory Frame Certificate -/

namespace Percolator.Verify.TypedVaultQueueNiDepCoreRun

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.TxForward LeanSVM.Verify.SymExec
open Percolator PercolatorVault Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedVaultDepositNoDilution Percolator.Verify.TypedVaultDepositNavPost

private theorem bind_at {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s t : SvmState} {a : α} (run : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, run]

private theorem invoke_baseline {s t : SvmState} {ix infos n seeds ns rc : UInt64}
    (run : sysInvokeSignedC ix infos n seeds ns s = .ok rc t) :
    t.cpiBaselineMem = (if s.cpiBaselineMem.isSome then some t.mem else s.cpiBaselineMem) := by
  unfold sysInvokeSignedC at run
  dsimp only at run
  repeat first
    | split at run
    | contradiction
  all_goals cases run
  all_goals simp_all

theorem transfer_baseline {tok src mint dst auth : AccountView} {amt : UInt64} {dec : UInt8}
    {s t : SvmState} (hRoom : 376 ≤ s.stackSp.toNat) (hSome : s.cpiBaselineMem.isSome = true)
    (run : CPI.tokenTransferChecked tok src mint dst auth amt dec s = .ok () t) :
    t.cpiBaselineMem = some t.mem := by
  have hDef : CPI.tokenTransferChecked tok src mint dst auth amt dec s =
      (do
        let accs4 ← stackAlloc 32
        storeU64 accs4 0 src
        storeU64 accs4 8 mint
        storeU64 accs4 16 dst
        storeU64 accs4 24 auth
        SplTokenSpecs.mirrorExecTransferChecked tok accs4 amt dec 0) s := rfl
  rw [hDef] at run
  unfold SplTokenSpecs.mirrorExecTransferChecked at run
  svm_symexec +split run
  have hB := invoke_baseline hcpi
  have mf {p a : Ptr} {w sg : UInt8} {x y : SvmState} (h : CPI.writeMeta p a w sg x = .ok () y) :
      y.cpiBaselineMem = x.cpiBaselineMem := by
    cases h
    rfl
  have nf {p a : Ptr} {x y : SvmState} (h : CPI.writeAccountInfo p a x = .ok () y) :
      y.cpiBaselineMem = x.cpiBaselineMem := by
    cases h
    rfl
  have xf {p pk mp nm dp dl : Ptr} {x y : SvmState}
      (h : CPI.writeInstruction p pk mp nm dp dl x = .ok () y) :
      y.cpiBaselineMem = x.cpiBaselineMem := by
    cases h
    rfl
  have base : s₁₈.cpiBaselineMem = s.cpiBaselineMem := by
    rw [xf hwriteInstruction, nf hwriteAccountInfo_3, nf hwriteAccountInfo_2,
        nf hwriteAccountInfo_1, nf hwriteAccountInfo,
        mf hwriteMeta_3, mf hwriteMeta_2, mf hwriteMeta_1, mf hwriteMeta]
    simp only [hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
    rfl
  simpa only [base, hSome, ite_true] using hB

def coreWrites (dex pfl : AccountView) (x : Ptr) : Prop :=
  inSpan (dex.dataPtr + Dex.vaultBalanceOff) 8 x ∨
  inSpan (dex.dataPtr + Dex.totalCapitalOff) 8 x ∨
  inSpan (pfl.dataPtr + PflOff.capital) 8 x

private theorem credit_tail_with_frame {s : SvmState} {dex pfl : AccountView} {amount : UInt64}
    (dexValid : SpanValid dex.dataPtr Dex.size) (pflValid : SpanValid pfl.dataPtr PflOff.size)
    (disj : spansDisjoint dex.dataPtr Dex.size pfl.dataPtr PflOff.size)
    (vaultRoom : (s.readU64 (dex.dataPtr + Dex.vaultBalanceOff)).toNat + amount.toNat < 2 ^ 64)
    (totalRoom : (s.readU64 (dex.dataPtr + Dex.totalCapitalOff)).toNat + amount.toNat < 2 ^ 64)
    (capitalRoom : (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat + amount.toNat < 2 ^ 64) :
    ∃ t, (do
      let _ ← Dex.add_vaultBalance dex.dataPtr amount
      let _ ← Dex.add_totalCapital dex.dataPtr amount
      let _ ← PortfolioHeader.add_capital pfl.dataPtr amount
      pure ()) s = .ok () t ∧
      MemStackOr s t (coreWrites dex pfl) ∧ t.cpiBaselineMem = s.cpiBaselineMem := by
  have vbValid := dexValid.field_noWrap (off := Dex.vaultBalanceOff) (w := 8) (by decide)
  have tcValid := dexValid.field_noWrap (off := Dex.totalCapitalOff) (w := 8) (by decide)
  have cpValid := pflValid.field_noWrap (off := PflOff.capital) (w := 8) (by decide)
  have vt : spansDisjoint (dex.dataPtr + Dex.vaultBalanceOff) 8 (dex.dataPtr + Dex.totalCapitalOff) 8 := by
    unfold spansDisjoint
    rw [vbValid.1, tcValid.1]
    change dex.dataPtr.toNat + 88 + 8 ≤ dex.dataPtr.toNat + 96 ∨ dex.dataPtr.toNat + 96 + 8 ≤ dex.dataPtr.toNat + 88
    omega
  have dexCap : spansDisjoint dex.dataPtr Dex.size (pfl.dataPtr + PflOff.capital) 8 :=
    spansDisjoint_symm (spansDisjoint_sub_left pflValid (by decide) (spansDisjoint_symm disj))
  have vc : spansDisjoint (dex.dataPtr + Dex.vaultBalanceOff) 8 (pfl.dataPtr + PflOff.capital) 8 :=
    spansDisjoint_sub_left dexValid (by decide) dexCap
  have tc : spansDisjoint (dex.dataPtr + Dex.totalCapitalOff) 8 (pfl.dataPtr + PflOff.capital) 8 :=
    spansDisjoint_sub_left dexValid (by decide) dexCap
  let t1 := s.writeU64 (dex.dataPtr + Dex.vaultBalanceOff) (s.readU64 (dex.dataPtr + Dex.vaultBalanceOff) + amount)
  have r1 : t1.readU64 (dex.dataPtr + Dex.totalCapitalOff) = s.readU64 (dex.dataPtr + Dex.totalCapitalOff) :=
    readU64_writeU64_disjoint_span _ _ _ _ vbValid.2.1 tcValid.2.1 vt
  let t2 := t1.writeU64 (dex.dataPtr + Dex.totalCapitalOff) (t1.readU64 (dex.dataPtr + Dex.totalCapitalOff) + amount)
  have r2 : t2.readU64 (pfl.dataPtr + PflOff.capital) = s.readU64 (pfl.dataPtr + PflOff.capital) := by
    change (t1.writeU64 _ _).readU64 _ = _
    rw [readU64_writeU64_disjoint_span _ _ _ _ tcValid.2.1 cpValid.2.1 tc]
    exact readU64_writeU64_disjoint_span _ _ _ _ vbValid.2.1 cpValid.2.1 vc
  have h1 := fwd_addU64AtErr dex.dataPtr Dex.vaultBalanceOff amount Err.arithmeticOverflow s vaultRoom vbValid.2.1
  have h2 := fwd_addU64AtErr dex.dataPtr Dex.totalCapitalOff amount Err.arithmeticOverflow t1
    (by rw [r1]
        exact totalRoom) tcValid.2.1
  have h3 := fwd_addU64AtErr pfl.dataPtr PflOff.capital amount Err.arithmeticOverflow t2
    (by rw [r2]
        exact capitalRoom) cpValid.2.1
  have hFr : MemStackOr s (t2.writeU64 (pfl.dataPtr + PflOff.capital)
      (t2.readU64 (pfl.dataPtr + PflOff.capital) + amount)) (coreWrites dex pfl) :=
    ((h1.mem.weaken (fun _ h => Or.inl h)).trans_same
      (h2.mem.weaken (fun _ h => Or.inr (Or.inl h)))).trans_same
      (h3.mem.weaken (fun _ h => Or.inr (Or.inr h)))
  refine ⟨_, ?_, hFr, rfl⟩
  unfold Dex.add_vaultBalance Dex.add_totalCapital PortfolioHeader.add_capital
  rw [bind_at h1.run, bind_at h2.run, bind_at h3.run]
  rfl

theorem core_deposit_exec {cs : SvmState} (I : CoreDepositInputs cs)
    (H : CoreCollateralSuccessInputs I) (hBaseSome : cs.cpiBaselineMem.isSome = true) :
    ∃ tMid ct, Core.dispatch ACC_MEM_LO cs = .ok () ct ∧
      MemStackOr cs tMid (transferBalanceWrites I.token I.vault) ∧
      MemStackOr tMid ct (coreWrites I.dex I.pfl) ∧
      ct.cpiBaselineMem = some tMid.mem := by
  obtain ⟨⟨⟩, tMid, exec, _⟩ := tokenTransferChecked_succeeds H.transfer H.transferRoom H.callerSigner
  have hMidBase : tMid.cpiBaselineMem = some tMid.mem :=
    transfer_baseline (Nat.le_trans (by decide) H.transferRoom.1) hBaseSome exec.run
  have dexRead : tMid.readU64 (I.dex.dataPtr + Dex.vaultBalanceOff) =
      cs.readU64 (I.dex.dataPtr + Dex.vaultBalanceOff) :=
    exec.mem.readU64_outside I.dexValid (by decide) (fun x hx => H.dexAvoid x (I.dexValid.inSpan_sub (by decide) hx))
  have totRead : tMid.readU64 (I.dex.dataPtr + Dex.totalCapitalOff) =
      cs.readU64 (I.dex.dataPtr + Dex.totalCapitalOff) :=
    exec.mem.readU64_outside I.dexValid (by decide) (fun x hx => H.dexAvoid x (I.dexValid.inSpan_sub (by decide) hx))
  have capRead : tMid.readU64 (I.pfl.dataPtr + PflOff.capital) = cs.readU64 (I.pfl.dataPtr + PflOff.capital) :=
    exec.mem.readU64_outside I.valid (by decide) (fun x hx d => I.avoid x (I.valid.inSpan_sub (by decide) hx) (by
      rcases d with s1 | s2
      · refine Or.inr (Or.inl ?_)
        change (I.token.dataPtr + 64).toNat ≤ x.toNat ∧ x.toNat < (I.token.dataPtr + 64).toNat + 8 at s1
        change (I.token.dataPtr + 64).toNat ≤ x.toNat ∧ x.toNat < (I.token.dataPtr + 64).toNat + 65
        omega
      · exact Or.inr (Or.inr (Or.inl s2))))
  obtain ⟨ct, hTail, hFrCore, hCtBase⟩ := credit_tail_with_frame I.dexValid I.valid I.disj
    (by rw [dexRead]
        exact H.vaultRoom) (by rw [totRead]
                               exact H.totalRoom) (by rw [capRead]
                                                      exact H.capitalRoom)
  have hDisp : Core.dispatch ACC_MEM_LO cs = .ok () ct := by
    have hHand : Core.VaultOps.handleDepositCollateral ACC_MEM_LO cs = .ok () ct := by
      have s1 : (AccountView.requireSigner I.owner) cs = .ok () cs := by
        have := H.signer
        svm_fwd_run
      have s2 : (AccountView.requireWritable I.dex) cs = .ok () cs := by
        have := H.wd
        svm_fwd_run
      have s3 : (AccountView.requireWritable I.pfl) cs = .ok () cs := by
        have := H.wp
        svm_fwd_run
      unfold Core.VaultOps.handleDepositCollateral
      rw [bind_at I.unpack]
      dsimp only
      rw [bind_at (require_succeeds _ _ cs (by simpa only [decide_eq_true_eq] using H.len)),
          bind_at s1, bind_at s2, bind_at s3, bind_at H.ownedDex, bind_at H.ownedPfl,
          bind_at H.dexKey, bind_at H.vaultMint, bind_at H.distinct,
          bind_at (show loadU64 I.ix.ptr 1 cs = .ok (cs.readU64 (I.ix.ptr + 1)) cs from rfl),
          bind_at (require_succeeds _ _ cs (by simpa only [decide_eq_true_eq] using H.positive)),
          bind_at (show Dex.get_decimals I.dex.dataPtr cs =
            .ok (cs.readU8 (I.dex.dataPtr + Dex.decimalsOff)) cs from rfl),
          bind_at exec.run]
      exact hTail
    unfold Core.dispatch
    rw [bind_at I.parseIx]
    dsimp only
    rw [bind_at (require_succeeds _ _ cs (decide_eq_true (UInt64.le_trans (by decide) H.len))),
        bind_at (show loadU8 I.ix.ptr 0 cs = .ok (cs.readU8 (I.ix.ptr + 0)) cs from rfl)]
    simp only [I.opcode]
    simpa [IxOp.depositCollateral, IxOp.initDex, IxOp.createMarket, IxOp.updateOracle, IxOp.initPortfolio] using hHand
  exact ⟨tMid, ct, hDisp, exec.mem, hFrCore, hCtBase.trans hMidBase⟩

theorem range_same (m n : UInt64 → UInt8) (p : Ptr) (len : Nat)
    (bound : p.toNat + len < 2 ^ 64)
    (same : ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + len → m x = n x) :
    memEqRangeBool m n p len = true := by
  induction len generalizing p with
  | zero => rfl
  | succ k ih =>
    have hp : (p + 1).toNat = p.toNat + 1 := u64_add_toNat_noWrap (b := 1) (by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      omega)
    have head := same p (Nat.le_refl _) (by omega)
    have tail := ih (p + 1) (by omega) (fun x lo hi => same x (by omega) (by omega))
    simp only [memEqRangeBool, head, beq_self_eq_true, tail, Bool.and_self]

theorem u64_add_inc_le {v : UInt64} (h : v ≤ MAX_ACCOUNT_DATA_LEN) :
    v ≤ v + MAX_PERMITTED_DATA_INCREASE :=
  UInt64.le_iff_toNat_le.mpr (by
    have hMax : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
    have hInc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    have hLe := UInt64.le_iff_toNat_le.mp h
    rw [u64_add_toNat_noWrap (by omega)]
    omega)

theorem cpi7_slot_geom {s u cs : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {perc dex pfl dep tok mint dv tp : AccountView}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWins : ∀ a ∈ [dex, pfl, dep, tok, mint, dv, tp], AccWindow a)
    (hNodup : ([dex, pfl, dep, tok, mint, dv, tp].map (accKey s)).Nodup)
    (hLenMax : ∀ a ∈ [dex, pfl, dep, tok, mint, dv, tp],
      s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (wire : CpiInvokeSpec s u call perc ix
      [(dex, 1, 0), (pfl, 1, 0), (dep, 0, 1), (tok, 1, 0), (mint, 0, 0), (dv, 1, 0), (tp, 0, 0)]
      [dex, pfl, dep, tok, mint, dv, tp])
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState (accKey s perc) u.mem (call.inv u) = some cs) :
    let specs := cpiCalleeAccSpecs u.mem (call.inv u)
    ∃ hSLen : specs.length = 7, ∀ k (hk : k < 7),
      let sp := specs[k]'(by rw [hSLen]
                             exact hk)
      let sl := accPtr ACC_MEM_LO specs k
      ACC_MEM_LO.toNat ≤ sl.toNat ∧ sl.toNat + 88 + sp.dataLen.toNat < 2 ^ 64 ∧
      88 + sp.dataLen.toNat ≤ sp.stride.toNat ∧ sp.dataLen ≤ MAX_ACCOUNT_DATA_LEN ∧
      cs.readU64 (sl + ABI.accDataLenOffset) = sp.dataLen := by
  have hv := marshalCpiCalleeState_valid_input hM
  obtain ⟨hRes, hLenI, hSpecs, _, hInfos⟩ := cpi7_resolve_positional wire hHi hWins hNodup
  have hMeta := cpi7_valid_slot_meta wire hHi hWins hNodup hPriv hM
  have hSLen : (cpiCalleeAccSpecs u.mem (call.inv u)).length = 7 := by
    rw [cpiCalleeAccSpecs_length hRes, hLenI]
  refine ⟨hSLen, fun k hk => ?_⟩
  have hkS : k < (cpiCalleeAccSpecs u.mem (call.inv u)).length := by
    rw [hSLen]
    exact hk
  have hSv := hv.slotsValid k hkS
  rw [ValidAccSlot, (hMeta.1 ⟨k, hk⟩).2] at hSv
  have hP := hv.accPtr_toNat (k := k) (Nat.le_of_lt hkS)
  have hLe := hv.noWrap
  have hOff := accOffsetNat_add_stride_le_total (accs := cpiCalleeAccSpecs u.mem (call.inv u)) hkS
  obtain ⟨_, _, _, hStr, _, _⟩ := cpi7_slot_str_disj hHi hWins hNodup hM wire
  have hDmSt : ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'hkS).dataLen ≤ MAX_ACCOUNT_DATA_LEN ∧
      88 + ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'hkS).dataLen.toNat ≤
        ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'hkS).stride.toNat := by
    have hI : k < (call.inv u).infos.length := by
      rw [hLenI]
      exact hk
    have hEqS : (cpiCalleeAccSpecs u.mem (call.inv u))[k]'hkS =
        cpiCalleeAccSpec u.mem (call.inv u) ((call.inv u).infos[k]'hI) := by
      simp only [hSpecs, List.getElem_map]
    have hFor {v : AccountView} {p : Ptr}
        (hV : [dex, pfl, dep, tok, mint, dv, tp][k]? = some v)
        (hIk : (call.inv u).infos[k]? = some (expectedCpiInfo s p v)) :
        ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'hkS).dataLen ≤ MAX_ACCOUNT_DATA_LEN ∧
        88 + ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'hkS).dataLen.toNat ≤
          ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'hkS).stride.toNat := by
      have hInfoK : (call.inv u).infos[k]'hI = expectedCpiInfo s p v :=
        Option.some.inj ((List.getElem?_eq_getElem hI).symm.trans hIk)
      have hDL : ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'hkS).dataLen =
          s.readU64 (v + ABI.accDataLenOffset) := by
        rw [hEqS, hInfoK]
        rfl
      refine ⟨hDL ▸ hLenMax v (List.mem_of_getElem? hV), ?_⟩
      rw [hDL]
      exact hStr k hk v _ hV rfl
    have hK7 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases hK7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hFor rfl (congrArg (·[0]?) hInfos)
    · exact hFor rfl (congrArg (·[1]?) hInfos)
    · exact hFor rfl (congrArg (·[2]?) hInfos)
    · exact hFor rfl (congrArg (·[3]?) hInfos)
    · exact hFor rfl (congrArg (·[4]?) hInfos)
    · exact hFor rfl (congrArg (·[5]?) hInfos)
    · exact hFor rfl (congrArg (·[6]?) hInfos)
  exact ⟨by omega, by omega, hDmSt.2, hDmSt.1, hSv.2.2.2.2.2.2.2.1⟩

end Percolator.Verify.TypedVaultQueueNiDepCoreRun

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiDepCoreRun."
