import Percolator.Verify.TypedInsDelayedExitStepsBCommit
import Percolator.Verify.TypedInsDelayedExitAuthExec
import LeanSVM.Verify.Hygiene

/-!
# Concrete Multi-User Steps Part B: LP B Op 2 Withdraw + 2,800-Slot Delay Trace (Issue #148)

Constructs the concrete 2-step `CompiledInsBufQueueTrace` across the 2,800-slot delay:
1. LP B executes compiled `InsuranceModule.dispatch` Op 2 (`Withdraw(100)`) -> Core Op 9 ->
   SPL `TransferChecked` (`CompiledInsBufQueueStep.insLiquidity` via
   `authentic_insuranceExecution_withdraw`), mutating `pool.totalShares : 2000 -> 1900` and
   `mkt.insurance : 4000 -> 3800` (strictly violating `InsCrossTxSync`),
2. `CompiledInsBufQueueStep.slotTick` advances clock `100 -> 2900`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitStepsB

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
  LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core Percolator.InsuranceModule
  Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
  Percolator.Verify.TypedModuleMathAndIns Percolator.Verify.TypedWithdrawQueueNiAgave
  Percolator.Verify.TypedQueueNiMath Percolator.Verify.TypedInsWithdrawExists
  Percolator.Verify.TypedCorePoolNavComplete Percolator.Verify.TypedCorePoolHistoryProjection
  Percolator.Verify.TypedInsQueueNiTrace Percolator.Verify.TypedInsDelayedExitAuthExec
  Percolator.Verify.TypedInsDelayedExitBridge Percolator.Verify.TypedInsDelayedExitFixture
  Percolator.Verify.TypedInsDelayedExitStepsA Percolator.Verify.TypedInsDelayedExitCommonSlots
  Percolator.Verify.TypedInsDelayedExitCommonWd1 Percolator.Verify.TypedInsDelayedExitStepBExec
  Percolator.Verify.TypedInsDelayedExitStepsBBytes
  Percolator.Verify.TypedInsDelayedExitStepsBCommit

private theorem fChain1_agree_fMetasB (stSl : UInt64) :
    ∀ m ∈ fMetasB, (fChain1 stSl).accts m.key = (fChain1 0).accts m.key := by
  intro m hm
  have hNe : m.key ≠ fRecA := by
    simp only [fMetasB, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact accts_eq_except_recA 100 (fRecAReqData stSl) (fRecAReqData 0) m.key hNe

private theorem lpB_meta_guards :
    (∀ m ∈ fMetasB, m.isWritable = true → m.key ≠ fBufPool) ∧
    BothProtRO fMetasB fRecA fProtBufRec := by
  have hAll : ∀ (target : Pubkey),
      fMetasB.all (fun m => !m.isWritable || (m.key != target)) = true →
      ∀ m ∈ fMetasB, m.isWritable = true → m.key ≠ target := fun target hA m hm hw => by
    have hM := List.all_eq_true.mp hA m hm
    simp only [hw, Bool.not_true, Bool.false_or, bne_iff_ne] at hM
    exact hM
  exact ⟨hAll fBufPool (by decide +kernel), fun m hm hw =>
    ⟨hAll fRecA (by decide +kernel) m hm hw, hAll fProtBufRec (by decide +kernel) m hm hw⟩⟩

private theorem ro_outside_fMetasB {k : Pubkey}
    (h : k = fBufPool ∨ k = fRecA ∨ k = fOwnerA ∨ k = fDestA ∨ k = fMintKey ∨
      k = splTokenProgId ∨ k = fCoreProg) :
    metaIsWritable fMetasB k = false := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem fChain12_ro_eq (stSl : UInt64) {k : Pubkey}
    (h : k = fBufPool ∨ k = fRecA ∨ k = fOwnerA ∨ k = fDestA ∨ k = fMintKey ∨
      k = splTokenProgId ∨ k = fCoreProg) :
    (fChain1 stSl).accts k = (fChain2 stSl).accts k := by
  have hNe : (fMktKey == k) = false ∧ (fInsPool == k) = false ∧ (fDexKey == k) = false ∧
      (fRecB == k) = false := by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  change (fAcctsOf (fRecAReqData stSl) fRecB0Data 4000 2000 4000 6000).find? (fun a => a.key == k) =
    (fAcctsOf (fRecAReqData stSl) fRecB1Data 3800 1900 3800 5800).find? (fun a => a.key == k)
  unfold fAcctsOf
  simp only [List.find?_cons]
  dsimp only [wAcct]
  simp only [hNe.1, hNe.2.1, hNe.2.2.1, hNe.2.2.2]

private theorem find_wAcct_neg {k own t : Pubkey} {d : ByteArray} {xs : List ChainAcct}
    (h : (k == t) = false) :
    (wAcct k own d :: xs).find? (fun a => a.key == t) = xs.find? (fun a => a.key == t) := by
  simp only [List.find?_cons, wAcct, h]

private theorem find_wAcct_pos {k own : Pubkey} {d : ByteArray} {xs : List ChainAcct} :
    (wAcct k own d :: xs).find? (fun a => a.key == k) = some (wAcct k own d) := by
  simp only [List.find?_cons, wAcct, beq_self_eq_true]

private theorem fChain2_lookup (stSl : UInt64) :
    (fChain2 stSl).accts fInsPool = some (wAcct fInsPool fModProg (fPoolData 0 1 1900)) ∧
    (fChain2 stSl).accts fDexKey = some (wAcct fDexKey fCoreProg (fDexData 5800 3800)) ∧
    (fChain2 stSl).accts fMktKey = some (wAcct fMktKey fCoreProg (fMktData 3800)) ∧
    (fChain2 stSl).accts fVaultKey =
      some (wAcct fVaultKey splTokenProgId (fTokData fVaultKey 10000)) := by
  unfold fChain2 fChainOf fAcctsOf
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [find_wAcct_neg (by decide +kernel)]
    exact find_wAcct_pos
  · repeat rw [find_wAcct_neg (by decide +kernel)]
    exact find_wAcct_pos
  · exact find_wAcct_pos
  · repeat rw [find_wAcct_neg (by decide +kernel)]
    exact find_wAcct_pos

/-- Concrete 2-step multi-user delay trace after LP A's `RequestWithdraw(400)`:
    1. LP B executes compiled `Withdraw(100)` (`pool.totalShares : 2000 -> 1900`,
       `mkt.insurance : 4000 -> 3800`, strictly violating `InsCrossTxSync`),
    2. Clock ticks `100 -> 2900`.
    Exports `snap2, snap3` whose committed post-delay chain agrees identically with `fChain3 stSl`
    on every account of LP A's final `Withdraw(400)` transaction! -/
theorem lpB_and_tick_trace (stSl : UInt64) :
    ∃ snap2 snap3 : Snapshot fTrack,
      CompiledInsBufQueueTrace fTrack fRecA fProtBufRec (fSnap1 stSl)
        [(fSnap1 stSl, snap2), (snap2, snap3)] snap3 ∧
      snap3.chain.slot = 2900 ∧
      snap3.nav = fNav1 ∧
      txAccSpecs snap3.chain fMetasW fSgW = txAccSpecs (fChain3 stSl) fMetasW fSgW ∧
      serializeLinkedInsTx snap3.chain fMetasW fSgW fIxW fModProg fCoreProg =
        serializeLinkedInsTx (fChain3 stSl) fMetasW fSgW fIxW fModProg fCoreProg ∧
      (AgaveTxBounds (fChain3 stSl) fMetasW fSgW fIxW →
        AgaveTxBounds snap3.chain fMetasW fSgW fIxW) ∧
      snap3.chain.acctOrEmpty fInsPool ≠ (fSnap1 stSl).chain.acctOrEmpty fInsPool ∧
      fieldNat ((fSnap1 stSl).chain.acctOrEmpty fInsPool) InsPoolOff.totalShares = 2000 ∧
      fieldNat (snap3.chain.acctOrEmpty fInsPool) InsPoolOff.totalShares = 1900 := by
  obtain ⟨postB, hDispB, hSlot0, hSlot3, hSlot4, hSlot7, hPreMod, hPostMod⟩ := lpB_slots_readback
  have hAgreeB := serializeTx_agree_eq (ix := fIxB) (progId := fModProg) (sg := fSgB)
    (fChain1_agree_fMetasB stSl) rfl rfl rfl rfl rfl rfl
  have hBndSt : AgaveTxBounds (fChain1 stSl) fMetasB fSgB fIxB := hAgreeB.2.2.1 boundsB0
  have hSpSt : txAccSpecs (fChain1 stSl) fMetasB fSgB = fSpecsB := hAgreeB.1
  have h1 := common_wd_part1 bInputs (s := fStateB) rfl rfl rfl
  dsimp only at h1
  let c2 : Chain := commitTx (fChain1 stSl) fMetasB fSgB postB
  let c3 : Chain := { c2 with slot := 2900 }
  have hC2Wr : ∀ (j : Nat) (hj : j < fMetasB.length) (k : Pubkey),
      (fMetasB[j]'hj).key = k → metaIsWritable fMetasB k = true →
      ((fChain1 stSl).acctOrEmpty k).executable = false →
      c2.accts k = some (readChainAcctFromSlot postB k (bV j) false) := fun j hj k hkj hw hex => by
    have hC := commitTx_writable_at_slot (fChain1 stSl) fMetasB fSgB postB hw hj hkj (by
      have h := wd_ndAll bInputs j hj
      simpa only [hSpSt, fSpecsB] using h)
    simpa only [c2, hSpSt, hex, bV] using hC
  have hLk2 := fChain2_lookup stSl
  have hC2Pool : c2.accts fInsPool = (fChain2 stSl).accts fInsPool := by
    have hEx : ((fChain1 stSl).acctOrEmpty fInsPool).executable = false := by
      unfold Chain.acctOrEmpty
      rw [fChain1_agree_fMetasB stSl ⟨fInsPool, true⟩ (by simp [fMetasB]), bInputs.a0]
      rfl
    rw [hC2Wr 0 (by decide) fInsPool rfl (by decide +kernel) hEx, hSlot0, hLk2.1]
  have hC2Dex : c2.accts fDexKey = (fChain2 stSl).accts fDexKey := by
    have hEx : ((fChain1 stSl).acctOrEmpty fDexKey).executable = false := by
      unfold Chain.acctOrEmpty
      rw [fChain1_agree_fMetasB stSl ⟨fDexKey, true⟩ (by simp [fMetasB]), bInputs.a3]
      rfl
    rw [hC2Wr 3 (by decide) fDexKey rfl (by decide +kernel) hEx, hSlot3, hLk2.2.1]
  have hC2Mkt : c2.accts fMktKey = (fChain2 stSl).accts fMktKey := by
    have hEx : ((fChain1 stSl).acctOrEmpty fMktKey).executable = false := by
      unfold Chain.acctOrEmpty
      rw [fChain1_agree_fMetasB stSl ⟨fMktKey, true⟩ (by simp [fMetasB]), bInputs.a4]
      rfl
    rw [hC2Wr 4 (by decide) fMktKey rfl (by decide +kernel) hEx, hSlot4, hLk2.2.2.1]
  have hC2Vault : c2.accts fVaultKey = (fChain2 stSl).accts fVaultKey := by
    have hEx : ((fChain1 stSl).acctOrEmpty fVaultKey).executable = false := by
      unfold Chain.acctOrEmpty
      rw [fChain1_agree_fMetasB stSl ⟨fVaultKey, true⟩ (by simp [fMetasB]), bInputs.a7]
      rfl
    rw [hC2Wr 7 (by decide) fVaultKey rfl (by decide +kernel) hEx, hSlot7, hLk2.2.2.2]
  have hC2RO : ∀ {k : Pubkey},
      (k = fBufPool ∨ k = fRecA ∨ k = fOwnerA ∨ k = fDestA ∨ k = fMintKey ∨
        k = splTokenProgId ∨ k = fCoreProg) →
      c2.accts k = (fChain2 stSl).accts k := fun hk =>
    (commitTx_readOnly_eq (fChain1 stSl) fMetasB fSgB postB (ro_outside_fMetasB hk)).trans
      (fChain12_ro_eq stSl hk)
  have hBound2 : Bound fTrack c2 fNav1 :=
    bound_of_accts_eq (fSnap2 stSl).bound hC2Mkt hC2Pool (hC2RO (Or.inl rfl))
  have hBound3 : Bound fTrack c3 fNav1 := bound_of_accts_eq hBound2 rfl rfl rfl
  let snap2 : Snapshot fTrack := ⟨c2, fNav1, hBound2⟩
  let snap3 : Snapshot fTrack := ⟨c3, fNav1, hBound3⟩
  have hExec0 : InsuranceExecution fCoreProg fInsPool fMktKey 2000 fStateB postB
      (fSnap1 stSl).nav.insurance fNav1.insurance := by
    have hV := serializeTxWithCpi_valid_input_of_bounds (fChain1 0) fMetasB fSgB fIxB fModProg
      fAuthCpi boundsB0
    have hCh := DispatchAuto.AccountCursorChain.of_valid hV
    let a : InsLiquidityAccounts :=
      ⟨10, bV 0, bV 1, bV 2, bV 3, bV 4, bV 5, bV 6, bV 7, bV 8, bV 9, bIx, bProgId⟩
    have hParse : a.Parsed ACC_MEM_LO fStateB :=
      ⟨hCh.parse, by decide, by decide, hCh.next 0 (by decide), hCh.next 1 (by decide),
        hCh.next 2 (by decide), hCh.next 3 (by decide), hCh.next 4 (by decide),
        hCh.next 5 (by decide), hCh.next 6 (by decide), hCh.next 7 (by decide),
        hCh.next 8 (by decide)⟩
    have hKind : peekPoolKind ACC_MEM_LO fStateB = .ok 0 fStateB := by
      unfold peekPoolKind
      dsimp only [fStateB]
      rw [bind_run hCh.parse]
      have hDL : (serializeTxWithCpi (fChain1 0) fMetasB fSgB fIxB fModProg fAuthCpi).readU64
          (accPtr ACC_MEM_LO (txAccSpecs (fChain1 0) fMetasB fSgB) 0 + ABI.accDataLenOffset) =
          168 := h1.2.2.1.2.2.2.1
      have hK0 : (serializeTxWithCpi (fChain1 0) fMetasB fSgB fIxB fModProg fAuthCpi).readU8
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs (fChain1 0) fMetasB fSgB) 0) +
            InsPoolOff.poolKind) = 0 := h1.2.2.1.2.2.1
      have hN10 : (UInt64.ofNat (txAccSpecs (fChain1 0) fMetasB fSgB).length) = 10 := by
        rw [txAccSpecs_length]
        rfl
      simp only [AccountView.dataLen, rawLoadU64, Bind.bind, SolanaM.bind, hDL, hN10]
      rw [show (decide ((10 : UInt64) ≥ 1) && decide ((168 : UInt64) > InsPoolOff.poolKind)) =
        true by decide]
      simp only [↓reduceIte, loadU8, rawLoadU8, hK0]
    have hMktOwn4 : accOwner fStateB (bV 4) = fCoreProg := by
      dsimp only [bV, fSpecsB]
      rw [wd_slotOwner (s := fStateB) bInputs rfl 4 (by decide)]
      change ((fChain1 0).acctOrEmpty fMktKey).owner = fCoreProg
      rw [wd_acctOrEmpty bInputs.a4]
      rfl
    have hMktKey4 : accKey fStateB (bV 4) = fMktKey := by
      dsimp only [bV, fSpecsB]
      exact (wd_slotKey (s := fStateB) bInputs rfl 4 (by decide)).trans (by simp [bInputs.metasEq])
    have hEx := authentic_insuranceExecution_withdraw (w := concreteTypedWorld) (a := a)
      (poolKey := fInsPool) (trackedKey := fMktKey) (cap := 2000) boundsB0 rfl (by decide +kernel)
      (by decide) (by decide) hDispB hKind hParse
      h1.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h1.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hMktKey4 hMktOwn4
      (UInt64.le_iff_toNat_le.mp h1.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      h1.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1 h1.2.2.1.2.2.2.2.2.2.2.2.2.2.1
      (by
        change (fStateB.readU64 (bIx.ptr + 1)).toNat <
          (fStateB.readU64 (AccountView.dataPtr (bV 0) + InsPoolOff.totalShares)).toNat
        have hB : fStateB.readU64 (bIx.ptr + 1) = 100 := h1.2.2.1.2.1
        have hT : fStateB.readU64 (AccountView.dataPtr (bV 0) + InsPoolOff.totalShares) = 2000 :=
          h1.2.2.1.2.2.2.2.2.2.1
        rw [hB, hT]
        decide)
    have hEx' : InsuranceExecution fCoreProg fInsPool fMktKey 2000 fStateB postB
        (moduleInsState fStateB (bV 4) (bV 0)) (moduleInsState postB (bV 4) (bV 0)) := hEx
    have hPreMod' : moduleInsState fStateB (bV 4) (bV 0) = (fSnap1 stSl).nav.insurance := hPreMod
    rwa [hPreMod', hPostMod] at hEx'
  have hStep1 : CompiledInsBufQueueStep fTrack fRecA fProtBufRec (fSnap1 stSl) snap2 :=
    .insLiquidity hBndSt rfl rfl (hAgreeB.2.2.2.1 fAuthCpi ▸ hExec0) lpB_meta_guards.1
      ⟨rfl, rfl, rfl⟩ lpB_meta_guards.2
  have hStep2 : CompiledInsBufQueueStep fTrack fRecA fProtBufRec snap2 snap3 :=
    .slotTick (by
      change (100 : UInt64) ≤ 2900
      decide) rfl ⟨rfl, rfl, rfl⟩
  have hAgreeW := serializeTx_agree_eq (c1 := c3) (c2 := fChain3 stSl) (metas := fMetasW)
    (sg := fSgW) (ix := fIxW) (progId := fModProg) (fun m hm => by
      simp only [fMetasW, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hC2Pool
      · exact hC2RO (Or.inr (Or.inl rfl))
      · exact hC2RO (Or.inr (Or.inr (Or.inl rfl)))
      · exact hC2Dex
      · exact hC2Mkt
      · exact hC2RO (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact hC2RO (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact hC2Vault
      · exact hC2RO (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact hC2RO (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    rfl rfl rfl rfl rfl rfl
  have hMut := fPool_mutated_by_lpB stSl
  have hC3Pool : snap3.chain.acctOrEmpty fInsPool = (fChain3 stSl).acctOrEmpty fInsPool := by
    unfold Chain.acctOrEmpty
    dsimp only [snap3, c3]
    rw [hC2Pool]
    rfl
  exact ⟨snap2, snap3, .snoc (.snoc (.refl _) hStep1) hStep2, rfl, rfl, hAgreeW.1,
    hAgreeW.2.2.2.2 fCoreProg, hAgreeW.2.2.1, hC3Pool.symm ▸ hMut.1, hMut.2.1,
    hC3Pool.symm ▸ hMut.2.2⟩

#print axioms lpB_and_tick_trace

end Percolator.Verify.TypedInsDelayedExitStepsB

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitStepsB."
