import Percolator.Verify.TypedInsDelayedExitStepsBCommit
import LeanSVM.Verify.Hygiene

/-!
# Concrete Multi-User Steps Part B: LP B Op 2 Withdraw + 2,800-Slot Delay Trace (Issue #148)

Constructs the concrete 2-step `CompiledInsBufQueueTrace` across the 2,800-slot delay:
1. LP B executes compiled `InsuranceModule.dispatch` Op 2 (`Withdraw(100)`) -> Core Op 9 ->
   SPL `TransferChecked` in committed CPI mode (`CompiledInsBufQueueStep.insLiquidityLinked`),
   atomically mutating `pool.totalShares : 2000 -> 1900`, `mkt.insurance : 4000 -> 3800`,
   `splVault : 10000 -> 9800`, and `fSrcB : 5000 -> 5200`,
2. `CompiledInsBufQueueStep.slotTick` advances clock `2900 -> 5700`.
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
  Percolator.Verify.TypedAgavePoolTrace Percolator.Verify.TypedAuthenticCoreReplayPrims
  Percolator.Verify.TypedInsQueueNiOpp Percolator.Verify.TypedInsQueueNiTrace
  Percolator.Verify.TypedAuthenticModuleExec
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
    all_goals decide +kernel
  exact accts_eq_except_recA 2900 (fRecAReqData stSl) (fRecAReqData 0) m.key hNe

private theorem fEnv : ModuleEnv concreteTypedWorld fTrack :=
  ⟨by decide, by decide, by decide, by decide,
    by unfold TypedWorld.isOffCurve ConcreteIsOffCurvePda
       decide +kernel,
    show fInsPool ≠ concreteTypedWorld.vaultKey by decide, by decide,
    by unfold TypedWorld.isOffCurve ConcreteIsOffCurvePda
       decide +kernel,
    show fBufPool ≠ concreteTypedWorld.vaultKey by decide, by decide, fun bump => ⟨bump, rfl⟩⟩

private theorem fChain1_inv (stSl : UInt64) : concreteTypedWorld.Inv (fChain1 stSl) := by
  have hDex : (fChain1 stSl).accts fDexKey = some (wAcct fDexKey fCoreProg (fDexData 6000 4000)) :=
    (fChain1_agree_fMetasB stSl ⟨fDexKey, true⟩ (by simp [fMetasB])).trans bInputs.a3
  have hVlt : (fChain1 stSl).accts fVaultKey =
      some (wAcct fVaultKey splTokenProgId (fTokData fVaultKey 10000)) :=
    (fChain1_agree_fMetasB stSl ⟨fVaultKey, true⟩ (by simp [fMetasB])).trans bInputs.a7
  have hCoreMem : ∀ {k : Pubkey} {a : ChainAcct}, (fChain1 stSl).accts k = some a →
      a.owner = fCoreProg →
      a = wAcct fMktKey fCoreProg (fMktData 4000) ∨
        a = wAcct fDexKey fCoreProg (fDexData 6000 4000) := by
    intro k a ha hOwn
    have hMem := List.mem_of_find?_eq_some ha
    simp only [fAcctsOf, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact Or.inr rfl
    all_goals
      dsimp only [wAcct] at hOwn
      exact absurd hOwn (by decide)
  refine ⟨wAcct fDexKey fCoreProg (fDexData 6000 4000),
    wAcct fVaultKey splTokenProgId (fTokData fVaultKey 10000), hDex,
    ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel,
    by unfold DexBucketsConserved
       decide +kernel,
    hVlt, ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun k a ha hM _ => ?_, fun k a ha hP _ => ?_⟩
  · rcases hCoreMem ha hM.1 with rfl | rfl
    · unfold MktGlobalInv
      decide +kernel
    · exact absurd hM.2.1 (by decide +kernel)
  · rcases hCoreMem ha hP.1 with rfl | rfl
    all_goals exact absurd hP.2.1 (by decide +kernel)

private theorem lpB_meta_guards :
    BothProtRO fMetasB fRecA fProtBufRec := by
  have hAll : ∀ (target : Pubkey),
      fMetasB.all (fun m => !m.isWritable || (m.key != target)) = true →
      ∀ m ∈ fMetasB, m.isWritable = true → m.key ≠ target := fun target hA m hm hw => by
    have hM := List.all_eq_true.mp hA m hm
    simp only [hw, Bool.not_true, Bool.false_or, bne_iff_ne] at hM
    exact hM
  exact fun m hm hw =>
    ⟨hAll fRecA (by decide +kernel) m hm hw, hAll fProtBufRec (by decide +kernel) m hm hw⟩

private theorem ro_outside_fMetasB {k : Pubkey}
    (h : k = fBufPool ∨ k = fRecA ∨ k = fOwnerA ∨ k = fDestA ∨ k = fMintKey ∨
      k = splTokenProgId ∨ k = fCoreProg) :
    metaIsWritable fMetasB k = false := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem fChain12_ro_eq (stSl : UInt64) {k : Pubkey}
    (h : k = fBufPool ∨ k = fRecA ∨ k = fOwnerA ∨ k = fDestA ∨ k = fMintKey ∨
      k = splTokenProgId ∨ k = fCoreProg) :
    (fChain1 stSl).accts k = (fChain2 stSl).accts k := by
  have hNe : (fMktKey == k) = false ∧ (fInsPool == k) = false ∧ (fDexKey == k) = false ∧
      (fRecB == k) = false ∧ (fSrcB == k) = false ∧ (fVaultKey == k) = false := by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  change (fAcctsOf (fRecAReqData stSl) fRecB0Data 4000 2000 4000 6000 5000 10000).find?
      (fun a => a.key == k) =
    (fAcctsOf (fRecAReqData stSl) fRecB1Data 3800 1900 3800 5800 5200 9800).find?
      (fun a => a.key == k)
  unfold fAcctsOf
  simp only [List.find?_cons]
  dsimp only [wAcct]
  simp only [hNe.1, hNe.2.1, hNe.2.2.1, hNe.2.2.2.1, hNe.2.2.2.2.1, hNe.2.2.2.2.2]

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
      some (wAcct fVaultKey splTokenProgId (fTokData fVaultKey 9800)) ∧
    (fChain2 stSl).accts fSrcB =
      some (wAcct fSrcB splTokenProgId (fTokData fOwnerB 5200)) := by
  unfold fChain2 fChainOf fAcctsOf
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [find_wAcct_neg (by decide +kernel)]
    exact find_wAcct_pos
  · repeat rw [find_wAcct_neg (by decide +kernel)]
    exact find_wAcct_pos
  · exact find_wAcct_pos
  · repeat rw [find_wAcct_neg (by decide +kernel)]
    exact find_wAcct_pos
  · repeat rw [find_wAcct_neg (by decide +kernel)]
    exact find_wAcct_pos

/-- Concrete 2-step multi-user delay trace after LP A's `RequestWithdraw(400)`:
    1. LP B executes compiled `Withdraw(100)` in committed CPI mode (`pool.totalShares : 2000 -> 1900`,
       `mkt.insurance : 4000 -> 3800`, `splVault : 10000 -> 9800`, `fSrcB : 5000 -> 5200`),
    2. Clock ticks `2900 -> 5700`.
    Exports `snap2, snap3` whose committed post-delay chain agrees identically with `fChain3 stSl`
    on every account of LP A's final `Withdraw(400)` transaction! -/
theorem lpB_and_tick_trace (stSl : UInt64) :
    ∃ snap2 snap3 : Snapshot fTrack,
      CompiledInsBufQueueTrace fTrack fRecA fProtBufRec (fSnap1 stSl)
        [(fSnap1 stSl, snap2), (snap2, snap3)] snap3 ∧
      snap3.chain.slot = 5700 ∧
      snap3.nav = fNav1 ∧
      txAccSpecs snap3.chain fMetasW fSgW = txAccSpecs (fChain3 stSl) fMetasW fSgW ∧
      serializeLinkedInsTx snap3.chain fMetasW fSgW fIxW fModProg fCoreProg =
        serializeLinkedInsTx (fChain3 stSl) fMetasW fSgW fIxW fModProg fCoreProg ∧
      (AgaveTxBounds (fChain3 stSl) fMetasW fSgW fIxW →
        AgaveTxBounds snap3.chain fMetasW fSgW fIxW) ∧
      snap3.chain.acctOrEmpty fInsPool ≠ (fSnap1 stSl).chain.acctOrEmpty fInsPool ∧
      fieldNat ((fSnap1 stSl).chain.acctOrEmpty fInsPool) InsPoolOff.totalShares = 2000 ∧
      fieldNat (snap3.chain.acctOrEmpty fInsPool) InsPoolOff.totalShares = 1900 ∧
      fieldNat ((fSnap1 stSl).chain.acctOrEmpty fVaultKey) 64 = 10000 ∧
      fieldNat (snap3.chain.acctOrEmpty fVaultKey) 64 = 9800 ∧
      fieldNat ((fSnap1 stSl).chain.acctOrEmpty fSrcB) 64 = 5000 ∧
      fieldNat (snap3.chain.acctOrEmpty fSrcB) 64 = 5200 := by
  obtain ⟨postB, hDispB, _, hSlot0, hSlot3, hSlot4, hSlot7, hSlot5⟩ := lpB_slots_readback
  have hAgreeB := serializeTx_agree_eq (ix := fIxB) (progId := fModProg) (sg := fSgB)
    (fChain1_agree_fMetasB stSl) rfl rfl rfl rfl rfl rfl
  have hBndSt : AgaveTxBounds (fChain1 stSl) fMetasB fSgB fIxB := hAgreeB.2.2.1 boundsB0
  have hSpSt : txAccSpecs (fChain1 stSl) fMetasB fSgB = fSpecsB := hAgreeB.1
  let c2 : Chain := commitTx (fChain1 stSl) fMetasB fSgB postB
  let c3 : Chain := { c2 with slot := 5700 }
  have hC2Wr : ∀ (j : Nat) (hj : j < fMetasB.length) (k own : Pubkey) (d : ByteArray),
      (fMetasB[j]'hj).key = k → metaIsWritable fMetasB k = true → ⟨k, true⟩ ∈ fMetasB →
      (fChain1 0).accts k = some (wAcct k own d) →
      c2.accts k = some (readChainAcctFromSlot postB k (bV j) false) := fun j hj k own d hkj hw hm ha => by
    have hEx : ((fChain1 stSl).acctOrEmpty k).executable = false := by
      unfold Chain.acctOrEmpty
      rw [fChain1_agree_fMetasB stSl ⟨k, true⟩ hm, ha]
      rfl
    have hC := commitTx_writable_at_slot (fChain1 stSl) fMetasB fSgB postB hw hj hkj (by
      have h := wd_ndAll bInputs j hj
      simpa only [hSpSt, fSpecsB] using h)
    simpa only [c2, hSpSt, hEx, bV] using hC
  have hLk2 := fChain2_lookup stSl
  have hC2Pool : c2.accts fInsPool = (fChain2 stSl).accts fInsPool := by
    rw [hC2Wr 0 (by decide) fInsPool _ _ rfl (by decide +kernel) (by simp [fMetasB]) bInputs.a0, hSlot0, hLk2.1]
  have hC2Dex : c2.accts fDexKey = (fChain2 stSl).accts fDexKey := by
    rw [hC2Wr 3 (by decide) fDexKey _ _ rfl (by decide +kernel) (by simp [fMetasB]) bInputs.a3, hSlot3, hLk2.2.1]
  have hC2Mkt : c2.accts fMktKey = (fChain2 stSl).accts fMktKey := by
    rw [hC2Wr 4 (by decide) fMktKey _ _ rfl (by decide +kernel) (by simp [fMetasB]) bInputs.a4, hSlot4, hLk2.2.2.1]
  have hC2Vault : c2.accts fVaultKey = (fChain2 stSl).accts fVaultKey := by
    rw [hC2Wr 7 (by decide) fVaultKey _ _ rfl (by decide +kernel) (by simp [fMetasB]) bInputs.a7, hSlot7, hLk2.2.2.2.1]
  have hC2SrcB : c2.accts fSrcB = (fChain2 stSl).accts fSrcB := by
    rw [hC2Wr 5 (by decide) fSrcB _ _ rfl (by decide +kernel) (by simp [fMetasB]) bInputs.a5, hSlot5, hLk2.2.2.2.2]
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
  have hStEq : serializeLinkedCoreTx concreteTypedWorld.progId (fSnap1 stSl).chain fMetasB fSgB
      fIxB fTrack.moduleId fAuthCpi = fStateB :=
    hAgreeB.2.2.2.2 fCoreProg
  let hExec : LinkedInsWithdrawExec fTrack (fSnap1 stSl) snap2 :=
    { metas := fMetasB, sg := fSgB, ix := fIxB, hCpi := fAuthCpi, post := postB
      env := fEnv, hInv := fChain1_inv stSl
      hDex := show (mktOf fNav0.market).dex = fDexKey by decide +kernel
      bounds := hBndSt, authentic := rfl, hLen := by decide, hOp := by decide, hPool0 := rfl
      hRetain := fun p hp => by
        have hP : (fChain1 stSl).accts fInsPool =
            some (wAcct fInsPool fModProg (fPoolData 0 1 2000)) :=
          (fChain1_agree_fMetasB stSl ⟨fInsPool, true⟩ (by simp [fMetasB])).trans bInputs.a0
        cases Option.some.inj (hp.symm.trans hP)
        decide +kernel
      hDisp := hStEq.symm ▸ hDispB, commit := rfl }
  have hStep1 : CompiledInsBufQueueStep fTrack fRecA fProtBufRec (fSnap1 stSl) snap2 :=
    .insLiquidityLinked hExec ⟨rfl, rfl, rfl⟩ lpB_meta_guards
  have hStep2 : CompiledInsBufQueueStep fTrack fRecA fProtBufRec snap2 snap3 :=
    .slotTick (by
      change (2900 : UInt64) ≤ 5700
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
  have hVlt0 : fieldNat ((fSnap1 stSl).chain.acctOrEmpty fVaultKey) 64 = 10000 := by
    change fieldNat ((fChain1 stSl).acctOrEmpty fVaultKey) 64 = 10000
    unfold Chain.acctOrEmpty
    rw [fChain1_agree_fMetasB stSl ⟨fVaultKey, true⟩ (by simp [fMetasB]), bInputs.a7]
    decide +kernel
  have hVlt1 : fieldNat (snap3.chain.acctOrEmpty fVaultKey) 64 = 9800 := by
    unfold Chain.acctOrEmpty
    dsimp only [snap3, c3]
    rw [hC2Vault, hLk2.2.2.2.1]
    decide +kernel
  have hSrc0 : fieldNat ((fSnap1 stSl).chain.acctOrEmpty fSrcB) 64 = 5000 := by
    change fieldNat ((fChain1 stSl).acctOrEmpty fSrcB) 64 = 5000
    unfold Chain.acctOrEmpty
    rw [fChain1_agree_fMetasB stSl ⟨fSrcB, true⟩ (by simp [fMetasB]), bInputs.a5]
    decide +kernel
  have hSrc1 : fieldNat (snap3.chain.acctOrEmpty fSrcB) 64 = 5200 := by
    unfold Chain.acctOrEmpty
    dsimp only [snap3, c3]
    rw [hC2SrcB, hLk2.2.2.2.2]
    decide +kernel
  exact ⟨snap2, snap3, .snoc (.snoc (.refl _) hStep1) hStep2, rfl, rfl, hAgreeW.1,
    hAgreeW.2.2.2.2 fCoreProg, hAgreeW.2.2.1, hC3Pool.symm ▸ hMut.1, hMut.2.1,
    hC3Pool.symm ▸ hMut.2.2, hVlt0, hVlt1, hSrc0, hSrc1⟩

#print axioms lpB_and_tick_trace

end Percolator.Verify.TypedInsDelayedExitStepsB

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitStepsB."
