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
  obtain ⟨postB, _, hWdB, hSlot0, hSlot3, hSlot4, hSlot7, hSlot5⟩ := lpB_slots_readback
  have hAgreeB := serializeTx_agree_eq (ix := fIxB) (progId := fModProg) (sg := fSgB)
    (fChain1_agree_fMetasB stSl) rfl rfl rfl rfl rfl rfl
  have hBndSt : AgaveTxBounds (fChain1 stSl) fMetasB fSgB fIxB := hAgreeB.2.2.1 boundsB0
  have hSpSt : txAccSpecs (fChain1 stSl) fMetasB fSgB = fSpecsB := hAgreeB.1
  have h1 := common_wd_part1 bInputs (s := fStateB) rfl rfl rfl
  dsimp only at h1
  let c2 : Chain := commitTx (fChain1 stSl) fMetasB fSgB postB
  let c3 : Chain := { c2 with slot := 5700 }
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
    rw [hC2Wr 7 (by decide) fVaultKey rfl (by decide +kernel) hEx, hSlot7, hLk2.2.2.2.1]
  have hC2SrcB : c2.accts fSrcB = (fChain2 stSl).accts fSrcB := by
    have hEx : ((fChain1 stSl).acctOrEmpty fSrcB).executable = false := by
      unfold Chain.acctOrEmpty
      rw [fChain1_agree_fMetasB stSl ⟨fSrcB, true⟩ (by simp [fMetasB]), bInputs.a5]
      rfl
    rw [hC2Wr 5 (by decide) fSrcB rfl (by decide +kernel) hEx, hSlot5, hLk2.2.2.2.2]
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
  have hV : ValidSerializedInput fStateB ACC_MEM_LO fSpecsB 9 :=
    (fun {s0 : SvmState} (h : ValidSerializedInput s0 ACC_MEM_LO fSpecsB 9) =>
      (⟨h.aboveAccLo, h.noWrap, h.lenLt64, h.numAccsEq, h.slotsValid, h.ixLenEq⟩ :
        ValidSerializedInput { s0 with linkedCalleeProgs := [pubkeyToBytes fCoreProg] }
          ACC_MEM_LO fSpecsB 9))
      (serializeTxWithCpi_valid_input_of_bounds (fChain1 0) fMetasB fSgB fIxB fModProg
        fAuthCpi boundsB0)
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
    rw [bind_run hCh.parse]
    have hN10 : (UInt64.ofNat fSpecsB.length) = 10 := by
      rw [fSpecsB, txAccSpecs_length]
      rfl
    simp only [AccountView.dataLen, rawLoadU64, Bind.bind, SolanaM.bind, hN10]
    rw [show fStateB.readU64 (accPtr ACC_MEM_LO fSpecsB 0 + ABI.accDataLenOffset) = 168 from
      h1.2.2.1.2.2.2.1, show (decide ((10 : UInt64) ≥ 1) &&
      decide ((168 : UInt64) > InsPoolOff.poolKind)) = true by decide]
    simp only [↓reduceIte, loadU8, rawLoadU8]
    rw [show fStateB.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO fSpecsB 0) +
      InsPoolOff.poolKind) = 0 from h1.2.2.1.2.2.1]
  have hMktKey4 : accKey fStateB (bV 4) = fMktKey := by
    dsimp only [bV, fSpecsB]
    exact (wd_slotKey (s := fStateB) bInputs rfl 4 (by decide)).trans (by simp [bInputs.metasEq])
  have hStEq : ({ serializeTxWithCpi (fSnap1 stSl).chain fMetasB fSgB fIxB fTrack.moduleId fAuthCpi
      with linkedCalleeProgs := [pubkeyToBytes concreteTypedWorld.progId] }) = fStateB :=
    hAgreeB.2.2.2.2 fCoreProg
  let hExec : LinkedInsWithdrawExec fTrack (fSnap1 stSl) snap2 :=
    { metas := fMetasB, sg := fSgB, ix := fIxB, hCpi := fAuthCpi, post := postB, v := a
      burn := 100, pay := 200, bounds := hBndSt, authentic := rfl, commit := rfl
      hKind := hStEq.symm ▸ hKind, hRun := hStEq.symm ▸ hWdB, hParse := hStEq.symm ▸ hParse
      hCore := hStEq.symm ▸ h1.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hMkt := hStEq.symm ▸ hMktKey4
      hMktLen := hStEq.symm ▸ (UInt64.le_iff_toNat_le.mp h1.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      hBurnLt := show 100 < fNav0.insuranceShares by decide
      hPayLe := show 200 ≤ 100 * (acctMktInsurance fNav0.market).toNat / fNav0.insuranceShares by decide +kernel
      hCashPost := show (acctMktInsurance fNav1.market).toNat =
        (acctMktInsurance fNav0.market).toNat - 200 by decide +kernel
      hFrontPost := show acctMktInsFronted fNav1.market = acctMktInsFronted fNav0.market by decide +kernel
      hStatusPost := show acctMktStatus fNav1.market = acctMktStatus fNav0.market by decide +kernel
      hSharesPost := show fNav1.insuranceShares = fNav0.insuranceShares - 100 by decide, bufRO := lpB_meta_guards.1 }
  have hStep1 : CompiledInsBufQueueStep fTrack fRecA fProtBufRec (fSnap1 stSl) snap2 :=
    .insLiquidityLinked hExec ⟨rfl, rfl, rfl⟩ lpB_meta_guards.2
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
