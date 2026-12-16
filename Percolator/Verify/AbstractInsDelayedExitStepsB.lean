import Percolator.Verify.AbstractInsDelayedExitStepB
import Percolator.Verify.TypedInsDelayedExitStepsBBytes
import Percolator.Verify.TypedInsDelayedExitCommonBytes
import LeanSVM.Verify.Hygiene
/-! # Concrete Multi-User Steps Part B: LP B Op 2 Withdraw + 2,800-Slot Delay Trace (Issue #148) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsDelayedExitStepsB
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.ChainLiveness Percolator Percolator.Core InsuranceModule
open TypedChainComposition TypedInsuranceSpecs TypedModuleMathAndIns TypedWithdrawQueueNiAgave
open TypedCorePoolNavComplete TypedCorePoolHistoryProjection TypedAgavePoolTrace AbstractInsQueueNiOpp
open AbstractInsQueueNiTrace AbstractAuthenticModuleExec TypedInsDelayedExitBridge TypedInsDelayedExitFixture
open TypedInsDelayedExitStepsA TypedInsDelayedExitStepsBBytes AbstractCpiWitnessKit AbstractInsDelayedExitStepB
private theorem fChain1_agree_fMetasB (stSl : UInt64) : ∀ m ∈ fMetasB, (fChain1 stSl).accts m.key = (fChain1 0).accts
    m.key := fun m hm => accts_eq_except_recA 2900 (fRecAReqData stSl) (fRecAReqData 0) m.key
  (bne_iff_ne.mp (List.all_eq_true.mp (by decide +kernel : fMetasB.all (·.key != fRecA) = true) m hm))
private theorem fEnv : ModuleEnv concreteTypedWorld fTrack :=
  ⟨by decide, by decide, by decide, by decide, TypedInsDelayedExitCommonBytes.fInsPool_offCurve,
    show fInsPool ≠ concreteTypedWorld.vaultKey by decide, by decide, TypedInsDelayedExitCommonBytes.fBufPool_offCurve,
    show fBufPool ≠ concreteTypedWorld.vaultKey by decide, by decide, fun bump => ⟨bump, rfl⟩⟩
private theorem fChain1_inv (stSl : UInt64) : concreteTypedWorld.Inv (fChain1 stSl) := by
  have hAg (k : Pubkey) (hm : ⟨k, true⟩ ∈ fMetasB) := fChain1_agree_fMetasB stSl ⟨k, true⟩ hm
  have hCore {k : Pubkey} {a : ChainAcct} (ha : (fChain1 stSl).accts k = some a) (hOwn : a.owner = fCoreProg) :
      a = wAcct fMktKey fCoreProg (fMktData 4000) ∨ a = wAcct fDexKey fCoreProg (fDexData 6000 4000) := by
    have hMem := List.mem_of_find?_eq_some ha
    simp only [fAcctsOf, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hOwn (by decide)
    · exact absurd hOwn (by decide)
    · exact Or.inr rfl
    all_goals
      dsimp only [wAcct] at hOwn
      exact absurd hOwn (by decide)
  have hDexC : DexBucketsConserved (dexOf (wAcct fDexKey fCoreProg (fDexData 6000 4000))) := by
    unfold DexBucketsConserved
    decide +kernel
  have hMktI : MktGlobalInv (mktOf (wAcct fMktKey fCoreProg (fMktData 4000))) := by
    unfold MktGlobalInv
    decide +kernel
  refine ⟨wAcct fDexKey fCoreProg (fDexData 6000 4000), wAcct fVaultKey splTokenProgId (fTokData fVaultKey 10000),
    (hAg fDexKey (by simp [fMetasB])).trans (optAcctEqb_eq (by decide +kernel)), ⟨rfl, by decide +kernel,
    by decide +kernel⟩, by decide +kernel, hDexC, (hAg fVaultKey (by simp [fMetasB])).trans (optAcctEqb_eq
    (by decide +kernel)), ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun _ _ ha hM _ => (hCore ha hM.1).elim (fun h => h ▸ hMktI) fun h =>
    absurd (h ▸ hM.2.1) (by decide +kernel), fun _ _ ha hP _ => (hCore ha hP.1).elim (fun h => absurd (h ▸ hP.2.1)
    (by decide +kernel)) fun h => absurd (h ▸ hP.2.1) (by decide +kernel)⟩
private theorem lpB_meta_guards : BothProtRO fMetasB fRecA fProtBufRec := fun m hm hw =>
  let hA (t : Pubkey) (h : fMetasB.all (fun m => !m.isWritable || (m.key != t)) = true) : m.key ≠ t :=
    bne_iff_ne.mp (by simpa only [hw, Bool.not_true, Bool.false_or] using List.all_eq_true.mp h m hm)
  ⟨hA fRecA (by decide +kernel), hA fProtBufRec (by decide +kernel)⟩
private theorem commit_accts_congr {c1 c2 : Chain} {metas : List TxAccMeta} {sg : List Pubkey} (s : SvmState)
    (hSp : txAccSpecs c1 metas sg = txAccSpecs c2 metas sg) {k : Pubkey} (hk : c1.accts k = c2.accts k) :
    (commitTx c1 metas sg s).accts k = (commitTx c2 metas sg s).accts k := by
  let rec go : ∀ ms ss idx (a1 a2 : Pubkey → Option ChainAcct), a1 k = a2 k → commitAcctsGo metas
      (txAccSpecs c2 metas sg) s idx ms ss a1 k = commitAcctsGo metas (txAccSpecs c2 metas sg) s idx ms ss a2 k
    | [], _, _, _, _, h | _ :: _, [], _, _, _, h => h
    | m :: rest, _ :: ss, idx, a1, a2, h => go rest ss (idx + 1) _ _ (by
        dsimp only
        split
        · exact if hMk : (k == m.key) = true then by simp only [hMk, ↓reduceIte] else by
            simp only [hMk, Bool.false_eq_true, ↓reduceIte, h]
        · exact h)
  rw [commitTx_accts_eq_go hSp k, commitTx_accts_eq_go rfl k]
  exact go metas _ 0 _ _ hk
/-- Concrete 2-step multi-user delay trace after LP A's `RequestWithdraw(400)`. -/
theorem lpB_and_tick_trace (stSl : UInt64) : ∃ snap2 snap3 : Snapshot fTrack, CompiledInsBufQueueTrace fTrack fRecA
    fProtBufRec (fSnap1 stSl) [(fSnap1 stSl, snap2), (snap2, snap3)] snap3 ∧ snap3.chain.slot = 5700 ∧ snap3.nav =
    fNav1 ∧ txAccSpecs snap3.chain fMetasW fSgW = txAccSpecs (fChain3 stSl) fMetasW fSgW ∧ serializeLinkedInsTx
    snap3.chain fMetasW fSgW fIxW fModProg fCoreProg = serializeLinkedInsTx (fChain3 stSl) fMetasW fSgW fIxW fModProg
    fCoreProg ∧ (AgaveTxBounds (fChain3 stSl) fMetasW fSgW fIxW → AgaveTxBounds snap3.chain fMetasW fSgW fIxW) ∧
    snap3.chain.acctOrEmpty fInsPool ≠ (fSnap1 stSl).chain.acctOrEmpty fInsPool ∧ fieldNat ((fSnap1
    stSl).chain.acctOrEmpty fInsPool) InsPoolOff.totalShares = 2000 ∧ fieldNat (snap3.chain.acctOrEmpty fInsPool)
    InsPoolOff.totalShares = 1900 ∧ fieldNat ((fSnap1 stSl).chain.acctOrEmpty fVaultKey) 64 = 10000 ∧ fieldNat
    (snap3.chain.acctOrEmpty fVaultKey) 64 = 9800 ∧ fieldNat ((fSnap1 stSl).chain.acctOrEmpty fSrcB) 64 = 5000 ∧
    fieldNat (snap3.chain.acctOrEmpty fSrcB) 64 = 5200 := by
  obtain ⟨postB, hDispB, hCom0⟩ := lpB_commit
  have hAgreeB := serializeTx_agree_eq (ix := fIxB) (progId := fModProg) (sg := fSgB) (fChain1_agree_fMetasB stSl) rfl
    rfl rfl rfl rfl rfl
  have hF2 {k : Pubkey} (hNe : (fRecA == k) = false) : (fChain2 0).accts k = (fChain2 stSl).accts k := by
    simp only [fChain2, fChainOf, fAcctsOf, wAcct, List.find?_cons, hNe]
  let c2 := commitTx (fChain1 stSl) fMetasB fSgB postB
  have hc2 : c2 = fChain2 stSl := chain_eq_of_accts_eq rfl rfl rfl rfl rfl rfl fun k =>
    if hA : k = fRecA then hA ▸ (commitTx_readOnly_eq (fChain1 stSl) fMetasB fSgB postB (by decide +kernel)).trans
      (by simp only [fChain1, fChain2, fChainOf, fAcctsOf, wAcct, List.find?_cons, show (fMktKey == fRecA) = false by
        decide, show (fInsPool == fRecA) = false by decide, show (fBufPool == fRecA) = false by decide, show (fDexKey
        == fRecA) = false by decide, beq_self_eq_true]) else (commit_accts_congr postB hAgreeB.1 (accts_eq_except_recA
      2900 (fRecAReqData stSl) (fRecAReqData 0) k hA)).trans ((congrArg (·.accts k) hCom0).trans (hF2
      (beq_false_of_ne (Ne.symm hA))))
  have hc3 : { c2 with slot := (5700 : UInt64) } = fChain3 stSl :=
    show { c2 with slot := 5700 } = { fChain2 stSl with slot := 5700 } from by rw [hc2]
  let snap2 : Snapshot fTrack := ⟨c2, fNav1, hc2 ▸ (fSnap2 stSl).bound⟩
  let snap3 : Snapshot fTrack := ⟨{ c2 with slot := 5700 }, fNav1, hc3 ▸ (fSnap3 stSl).bound⟩
  have hCh3 : snap3.chain = fChain3 stSl := hc3
  have hStEq : TypedAuthenticCoreReplayPrims.serializeLinkedCoreTx concreteTypedWorld.progId (fSnap1 stSl).chain fMetasB
      fSgB fIxB fTrack.moduleId fAuthCpi = bFast := (hAgreeB.2.2.2.2 fCoreProg).trans bFast_eq
  let hExec : LinkedInsWithdrawExec fTrack (fSnap1 stSl) snap2 := {
    metas := fMetasB, sg := fSgB, ix := fIxB, hCpi := fAuthCpi, post := postB, env := fEnv, hInv := fChain1_inv stSl,
    hDex := show (mktOf fNav0.market).dex = fDexKey by decide +kernel, bounds := hAgreeB.2.2.1 boundsB0, authentic :=
    rfl, hLen := by decide, hOp := by decide, hPool0 := rfl, hRetain := fun _ hp => Option.some.inj (hp.symm.trans
    ((fChain1_agree_fMetasB stSl ⟨fInsPool, true⟩ (by simp [fMetasB])).trans (optAcctEqb_eq (by decide +kernel) :
    (fChain1 0).accts fInsPool = some (wAcct fInsPool fModProg (fPoolData 0 1 2000))))) ▸ by decide +kernel, hDisp :=
    hStEq.symm ▸ hDispB, commit := rfl }
  have hMut := fPool_mutated_by_lpB stSl
  have hRd1 (k : Pubkey) (hm : ⟨k, true⟩ ∈ fMetasB) : (fChain1 stSl).acctOrEmpty k = (fChain1 0).acctOrEmpty k := by
    simp only [Chain.acctOrEmpty, fChain1_agree_fMetasB stSl ⟨k, true⟩ hm]
  have hVlt3 (k : Pubkey) (hNe : (fRecA == k) = false) (v : Nat) (h : fieldNat ((fChain3 0).acctOrEmpty k) 64 = v) :
      fieldNat ((fChain3 stSl).acctOrEmpty k) 64 = v := by
    simpa only [Chain.acctOrEmpty, show (fChain3 stSl).accts k = (fChain3 0).accts k from (hF2 hNe).symm] using h
  exact ⟨snap2, snap3, .snoc (.snoc (.refl _) (.insLiquidityLinked hExec ⟨rfl, rfl, rfl⟩ lpB_meta_guards))
    (.slotTick (show (2900 : UInt64) ≤ 5700 by decide) rfl ⟨rfl, rfl, rfl⟩), rfl, rfl, hCh3.symm ▸ rfl, hCh3.symm ▸
    rfl, fun h => hCh3.symm ▸ h, hCh3.symm ▸ hMut.1, hMut.2.1, hCh3.symm ▸ hMut.2.2, (hRd1 fVaultKey (by simp
    [fMetasB])).symm ▸ by decide +kernel, hCh3.symm ▸ hVlt3 fVaultKey (by decide) _ (by decide +kernel), (hRd1 fSrcB
    (by simp [fMetasB])).symm ▸ by decide +kernel, hCh3.symm ▸ hVlt3 fSrcB (by decide) _ (by decide +kernel)⟩
end Percolator.Verify.AbstractInsDelayedExitStepsB
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsDelayedExitStepsB."
