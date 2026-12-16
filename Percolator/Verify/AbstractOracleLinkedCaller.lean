import Percolator.Verify.AbstractOracleLinkedCrankSplit
import Percolator.Verify.AbstractOracleLinkedInvoke
import Percolator.Verify.AbstractOracleLinkedSlots
import Percolator.Verify.AbstractLinkedCoreClock
import LeanSVM.Verify.Hygiene

/-!
Caller side of compiled `OracleAdapter` Op 1 on a linked Core transaction (Issue #176).

`crank_linked_caller` turns a successful `handleCrank` run on `serializeLinkedCoreTx` under the clock-carrying
handler into the facts the marshal replay needs, all derived from the run and `AgaveTxBounds`: at least five
metas whose first five slots are canonical, the adapter account owned by the adapter program, a pre-CPI
state `sP` whose memory above the stack differs from the entry state only inside the adapter slot window,
the marshalled 2-account wire at the syscall state `v` with its configuration fields and `UpdateOracle`
opcode byte, the successful `sysInvokeSignedC`, and a final state that differs from the CPI result only
inside the adapter slot window.
-/
namespace Percolator.Verify.AbstractOracleLinkedCaller

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open Percolator OracleAdapter Percolator.Verify.AbstractAuthenticCorePoolFrame
open Percolator.Verify.AbstractAuthenticCoreReplayPrims Percolator.Verify.AbstractLinkedCoreClock
open Percolator.Verify.AbstractOracleLinkedCalm Percolator.Verify.AbstractOracleLinkedCrankSplit
open Percolator.Verify.AbstractOracleLinkedInvoke Percolator.Verify.AbstractOracleLinkedSlots

private theorem cursor_step {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (valid : ValidSerializedInput s ACC_MEM_LO specs ixLen) {k : Nat} (hk : k < specs.length)
    {cur next : AccountView} (hCur : cur = accPtr ACC_MEM_LO specs k)
    (hStep : AccountView.nextCursor cur s = .ok next s) : next = accPtr ACC_MEM_LO specs (k + 1) := by
  subst hCur
  rw [valid.nextCursor_at hk] at hStep
  exact (SvmStep.ok.inj hStep).1.symm

/-- The publication commit writes only inside `[aData + 312, aData + 328)`. -/
theorem commit_wr {aData nb cs : UInt64} {s t : SvmState} (run : commitBasePublication aData nb cs s = .ok () t) :
    Wr (WSpan (aData + 312) 16) s t := by
  unfold commitBasePublication at run
  split at run
  · obtain ⟨_, s1, h1, h2⟩ := (bind_ok_iff ..).mp run
    exact (wr_u64 h1 fun x h => h.mono (by decide)).trans
      (wr_u64 h2 fun x h => by
        have h' : WSpan (aData + 312 + 8) 8 x := by
          rw [u64_add_assoc]
          exact h
        exact h'.of_shift.mono (by decide))
  · cases run
    exact ⟨⟨_, rfl⟩, fun _ _ => rfl⟩

theorem progId_read {coreId modId : Pubkey} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} (bounds : AgaveTxBounds c metas sg ix) :
    readPubkey (serializeLinkedCoreTx coreId c metas sg ix modId hCpi)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat ix.size) = modId :=
  serializeTx_progId_eq c metas sg ix modId bounds

/-- Slot identification of a crank run: five canonical slots, the adapter owner and size, the `Quiet` prefix
    up to the CPI builder on slots 0, 1, 3 and 4, and the publication commit. -/
theorem crank_pre {coreId adpId : Pubkey} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {post : SvmState} (bounds : AgaveTxBounds c metas sg ix)
    (hRun : handleCrank ACC_MEM_LO
      (serializeLinkedCoreTx coreId c metas sg ix adpId (linkedCoreClock coreId c)) = .ok () post) :
    ∃ (hLen : 5 ≤ metas.length) (sP sQ : SvmState) (newP : UInt64) (fs : UInt8) (fe nb cs : UInt64),
      let s0 := serializeLinkedCoreTx coreId c metas sg ix adpId (linkedCoreClock coreId c)
      let specs := txAccSpecs c metas sg
      (∀ k : Fin 5, (specs[k.val]'(txAccSpecs_length c metas sg ▸ Nat.lt_of_lt_of_le k.isLt hLen)).isDup = false) ∧
      (c.acctOrEmpty (metas[0]'(by omega)).key).owner = adpId ∧
      (312 ≤ (specs[0]'(txAccSpecs_length c metas sg ▸ (by omega))).dataLen.toNat ∧
        (specs[0]'(txAccSpecs_length c metas sg ▸ (by omega))).dataLen.toNat ≤ 328) ∧
      Quiet (fun x => WSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + AdpOff.ewmaPrice) 8 x) s0 sP ∧
      s0.stackSp.toNat ≤ sP.stackSp.toNat + 4096 ∧
      invokeOracleUpdate (accPtr ACC_MEM_LO specs 0) (accPtr ACC_MEM_LO specs 1) (accPtr ACC_MEM_LO specs 3)
        (accPtr ACC_MEM_LO specs 4) newP fs fe sP = .ok () sQ ∧
      commitBasePublication (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) nb cs sQ = .ok () post := by
  let s0 := serializeLinkedCoreTx coreId c metas sg ix adpId (linkedCoreClock coreId c)
  let specs := txAccSpecs c metas sg
  have valid : ValidSerializedInput s0 ACC_MEM_LO specs (UInt64.ofNat ix.size) :=
    serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix adpId _ bounds
  have hSV : 8192 ≤ STACK_MEM_HI.toNat := by decide
  have hSp0 : s0.stackSp.toNat = STACK_MEM_HI.toNat := rfl
  obtain ⟨n, adp, ixS, progId, mkt, feed, orac, perc, sP, sQ, newP, fs, fe, nb, cs, hParse, hGe, hc0, hc1, hc2, hc3,
    ⟨hm0, hm1, hm2, hm3, hm4⟩, hOwn, hVS, hQ, hBud, hInv, hCommit⟩ := crank_split (s := s0) (by
      rw [hSp0]
      omega) hRun
  have parsedEq := (SvmStep.ok.inj (valid.parseIxOnly_valid.symm.trans hParse)).1
  have countEq := congrArg Prod.fst parsedEq
  dsimp only at countEq
  have hSL : specs.length = metas.length := txAccSpecs_length c metas sg
  have hN : n.toNat = metas.length := by
    rw [← countEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64, hSL]
  have hLen : 5 ≤ metas.length := hN ▸ UInt64.le_iff_toNat_le.mp hGe
  have e0 : adp = accPtr ACC_MEM_LO specs 0 := (congrArg (fun r => r.2.1) parsedEq).symm
  have ep : progId = afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size :=
    (congrArg (fun r => r.2.2.2) parsedEq).symm
  have e1 := cursor_step valid (by omega) e0 hc0
  have e2 := cursor_step valid (by omega) e1 hc1
  have e3 := cursor_step valid (by omega) e2 hc2
  have e4 := cursor_step valid (by omega) e3 hc3
  subst e0 e1 e2 e3 e4 ep
  have hNd : ∀ k : Fin 5, (specs[k.val]'(hSL ▸ Nat.lt_of_lt_of_le k.isLt hLen)).isDup = false := fun k => by
    refine nonDup_of_marker_on_validInput valid (hSL ▸ Nat.lt_of_lt_of_le k.isLt hLen) ?_
    rcases (by omega : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4) with eq | eq | eq | eq | eq
    · rw [eq]
      exact hm0
    · rw [eq]
      exact hm1
    · rw [eq]
      exact hm2
    · rw [eq]
      exact hm3
    · rw [eq]
      exact hm4
  have h0S : 0 < specs.length := by omega
  obtain ⟨hb1, hb2, hb3, _, hb5, hb6⟩ := nonDup_slot_bounds valid h0S (hNd 0)
  have hSlot0 := valid.slotsValid 0 h0S
  simp only [ValidAccSlot, show (specs[0]'h0S).isDup = false from hNd 0, Bool.false_eq_true, ↓reduceIte] at hSlot0
  have hOwn0 : (c.acctOrEmpty (metas[0]'(by omega)).key).owner = adpId := by
    have hF : (specs[0]'h0S).owner = (c.acctOrEmpty (metas[0]'(by omega)).key).owner :=
      (txAccSpecs_nonDup_fields c metas sg (j := 0) (by omega) (hNd 0)).2.1
    have hPE : readPubkey s0 (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) = adpId :=
      progId_read bounds
    have hS : readPubkey s0 (AccountView.ownerPtr (accPtr ACC_MEM_LO specs 0)) = (specs[0]'h0S).owner :=
      hSlot0.2.2.2.2.2.1
    rw [← hF, ← hS, hOwn]
    exact hPE
  have hDl0 : 312 ≤ (specs[0]'h0S).dataLen.toNat ∧ (specs[0]'h0S).dataLen.toNat ≤ 328 := by
    rw [hb3] at hVS
    simp only [validAdapterSize, Bool.or_eq_true, beq_iff_eq] at hVS
    rcases hVS with h | h
    all_goals
      rw [h]
      decide
  exact ⟨hLen, sP, sQ, newP, fs, fe, nb, cs, hNd, hOwn0, hDl0, hQ, hBud, hInv, hCommit⟩

theorem crank_linked_caller {coreId adpId : Pubkey} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {post : SvmState} (bounds : AgaveTxBounds c metas sg ix)
    (hRun : handleCrank ACC_MEM_LO
      (serializeLinkedCoreTx coreId c metas sg ix adpId (linkedCoreClock coreId c)) = .ok () post) :
    ∃ (hLen : 5 ≤ metas.length) (sP v sQ : SvmState) (call : CpiCallArgs) (dp : Ptr),
      let s0 := serializeLinkedCoreTx coreId c metas sg ix adpId (linkedCoreClock coreId c)
      let specs := txAccSpecs c metas sg
      (∀ k : Fin 5, (specs[k.val]'(txAccSpecs_length c metas sg ▸ Nat.lt_of_lt_of_le k.isLt hLen)).isDup = false) ∧
      (c.acctOrEmpty (metas[0]'(by omega)).key).owner = adpId ∧
      CleanAbove c metas sg s0 sP ∧ sP.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      dp.toNat + 18 ≤ STACK_MEM_HI.toNat ∧
      CpiInvokeSpec sP v call (accPtr ACC_MEM_LO specs 4) ⟨dp, 18⟩
        [(accPtr ACC_MEM_LO specs 1, 1, 0), (accPtr ACC_MEM_LO specs 3, 0, 1)]
        [accPtr ACC_MEM_LO specs 1, accPtr ACC_MEM_LO specs 3] ∧
      v.cpiHandler = linkedCoreClock coreId c ∧ v.linkedCalleeProgs = [pubkeyToBytes coreId] ∧
      v.txDataAllocated = 0 ∧ v.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      v.mem dp = IxOp.updateOracle ∧
      sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen v = .ok 0 sQ ∧
      CleanAbove c metas sg sQ post := by
  let s0 := serializeLinkedCoreTx coreId c metas sg ix adpId (linkedCoreClock coreId c)
  let specs := txAccSpecs c metas sg
  have valid : ValidSerializedInput s0 ACC_MEM_LO specs (UInt64.ofNat ix.size) :=
    serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix adpId _ bounds
  have hSV : 8192 ≤ STACK_MEM_HI.toNat := by decide
  have hSp0 : s0.stackSp.toNat = STACK_MEM_HI.toNat := rfl
  obtain ⟨hLen, sP, sQ, newP, fs, fe, nb, cs, hNd, hOwn0, hDl0, hQ, hBud, hInv, hCommit⟩ := crank_pre bounds hRun
  have hBud' : s0.stackSp.toNat ≤ sP.stackSp.toNat + 4096 := hBud
  have hSL : specs.length = metas.length := txAccSpecs_length c metas sg
  have h0S : 0 < specs.length := by omega
  obtain ⟨hb1, hb2, hb3, _, hb5, hb6⟩ := nonDup_slot_bounds valid h0S (hNd 0)
  rw [hb3] at hb5
  have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have n88 : ABI.accDataOffset.toNat = 88 := rfl
  have eD : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 88 := by
    rw [AccountView.dataPtr]
    exact u64_add_toNat_noWrap (by omega)
  have hWin (k : UInt64) (w : Nat) (hk : k.toNat + w ≤ 328) (x : Ptr)
      (hx : WSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + k) w x) :
      ∃ h0 : 0 < specs.length, (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat ≤ x.toNat ∧
        x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat + (specs[0]'h0).dataLen.toNat + 10240 := by
    have eK : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + k).toNat =
        (accPtr ACC_MEM_LO specs 0).toNat + 88 + k.toNat := by
      rw [u64_add_toNat_noWrap (by omega), eD]
    have hIn := (WSpan.iff_inSpanNat (by omega)).mp hx
    unfold inSpanNat at hIn
    exact ⟨h0S, by omega, by omega⟩
  have hClean : CleanAbove c metas sg s0 sP := fun x hx hn =>
    hQ.mem x (hSp0 ▸ hx) fun hW => hn (hWin AdpOff.ewmaPrice 8 (by decide) x hW)
  have hHi : sP.stackSp.toNat ≤ STACK_MEM_HI.toNat := hSp0 ▸ hQ.spLe
  have hPost : CleanAbove c metas sg sQ post := fun x _ hn =>
    (commit_wr hCommit).2 x fun hW => hn (hWin 312 16 (by decide) x hW)
  obtain ⟨m, spv, hEq⟩ := hQ.plain
  have hC : sP.cpiHandler = linkedCoreClock coreId c := by
    rw [hEq]
    rfl
  have hL : sP.linkedCalleeProgs = [pubkeyToBytes coreId] := by
    rw [hEq]
    rfl
  have hT : sP.txDataAllocated = 0 := by
    rw [hEq]
    rfl
  have hP : sP.callerSlotPrivileges = s0.callerSlotPrivileges := by rw [hEq]
  have room : StackRoom sP 280 := ⟨by omega, hHi⟩
  have nz : (280 : UInt64) < sP.stackSp := UInt64.lt_iff_toNat_lt.mpr (by
    have : (280 : UInt64).toNat = 280 := rfl
    omega)
  have hMem (j : Fin 5) : WireAuto.CpiBufAuto.inAccMem (accPtr ACC_MEM_LO specs j.val) 88 := by
    obtain ⟨h1, h2, h3, _, h5, h6⟩ := nonDup_slot_bounds valid (k := j.val) (by omega) (hNd j)
    rw [h3] at h5
    exact ⟨by omega, by omega⟩
  obtain ⟨v, wire, sys, hVL, hVT, hOp⟩ := invoke_spec room nz (hMem 1) (hMem 3) hInv
  have hBuf : (sP.stackSp - 280).toNat = sP.stackSp.toNat - 280 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr room.1)
  have hDp : (sP.stackSp - 280 + 184).toNat + 18 ≤ STACK_MEM_HI.toNat := by
    have : (184 : UInt64).toNat = 184 := rfl
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  exact ⟨hLen, sP, v, sQ, _, _, hNd, hOwn0, hClean, hHi, hDp, wire, wire.handler.trans hC, hVL.trans hL,
    hVT.trans hT, wire.privileges.trans hP, hOp, sys, hPost⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOracleLinkedCaller."
end Percolator.Verify.AbstractOracleLinkedCaller
