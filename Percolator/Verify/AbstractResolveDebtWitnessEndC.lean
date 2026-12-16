import Percolator.Verify.AbstractWindDownZeroPnlResolve
import LeanSVM.Verify.Hygiene

/-!
Zero-pool `ResolveMarket` (Op 16) constructive dispatch for a wind-down market with
`totalPosPnl = 0`, `realizedPool = 0`, `buffer = 0`, and `rewardRecipient = Pubkey.zero`
(allowing arbitrary `insurance ≥ 0` and `insFronted > 0` write-off).
-/

namespace Percolator.Verify.AbstractResolveDebtWitnessEndC

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto
open ChainLiveness TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts
open LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownTrace
open Percolator.Verify.TypedOutageExit Percolator.Verify.AbstractWindDownComplete
open Percolator.Verify.AbstractWindDownZeroPnlSweep Percolator.Verify.TypedGeneralLiveness

private theorem read_pre_c {c metas sg ix pid n} {α : Type} (codec : TypedStructCodec α)
    (b : TxSlotBundle c metas sg ix pid n) {i : Fin n} (nd : b.nonDup i = true) {a : ChainAcct}
    (ha : c.accts (b.key i) = some a) (le : codec.size.toNat ≤ (b.acct i).data.size) :
    codec.readBytes a.data = codec.read b.sPre (b.dataPtr i.val) := by
  simpa only [slot_acct b ha, TxSlotBundle.dataPtr] using ((slotFacts b i.isLt nd).readStruct codec le).symm

private theorem slot_prep_c {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) (i : Fin n)
    {a : ChainAcct} {sz : UInt64} {magic : UInt32} (nd : b.nonDup i = true) (ha : c.accts (b.key i) = some a)
    (ho : a.owner = pid) (hs : a.data.size = sz.toNat) (fit : 4 ≤ sz.toNat) (hm : byteArrayReadU32 a.data 0 = magic) :
    checkOwnedMagic (b.slotPtr i.val) b.progIdPtr sz magic PErr.invalidMagic b.sPre = .ok () b.sPre ∧
      SpanValid (b.dataPtr i.val) sz ∧ sz.toNat ≤ (b.acct i).data.size := by
  have om := owned_magic b nd ha ho hs fit hm (err := PErr.invalidMagic)
  obtain ⟨-, -, -, -, -, -, hsp⟩ := b.lift_checkOwnedMagic nd fit om
  exact ⟨om, hsp, slot_acct b ha ▸ Nat.le_of_eq hs.symm⟩

private theorem sweep_zero_pool_no_rew {d m : Ptr} {s : SvmState} {D : Dex} {M : Market}
    (dspan : SpanValid d Dex.size) (mspan : SpanValid m Market.size)
    (disj : ∀ x, inSpan d Dex.size x → inSpan m Market.size x → False)
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hP : M.totalPosPnl = 0) (hSt : M.status = STATUS_RESOLVED)
    (hPool : M.realizedPool = 0) (hBuf : M.buffer = 0) (hRew : M.rewardRecipient = Pubkey.zero) :
    ∃ s', Core.Kernels.sweepResolvedDust d m s = .ok () s' ∧
      Dex.read s' d = D ∧ Market.read s' m = { M with insFronted := 0 } ∧
      MemStackOr s s' (inSpan m Market.size) := by
  let s1 := s.writeU64 (m + Market.insFrontedOff) 0
  obtain ⟨rd1, w1⟩ := Market.read_after_set_insFronted m 0 s s1 mspan rfl
  have mf1 : MemStackOr s s1 (inSpan m Market.size) := struct_frame_span mspan (by decide) w1 fun _ h => h
  have hD1 : Dex.read s1 d = D :=
    (Dex.read_eq_of_memStackOr dspan mf1 (fun _ hx hy => disj _ hx hy)).trans hD
  have hM1 : Market.read s1 m = { M with insFronted := 0 } := rd1.trans (hM ▸ rfl)
  have hRewEq : readPubkey s (Market.ptr_rewardRecipient m) = Pubkey.zero :=
    (congrArg Market.rewardRecipient hM).trans hRew
  refine ⟨s1, ?_, hD1, hM1, mf1⟩
  unfold Core.Kernels.sweepResolvedDust
  refine bind_step (fieldRun Market.totalPosPnl hM) ?_
  rw [hP, ite_eq_left (by decide)]
  refine bind_step (pubkeyIsZero_eq _ _) (bind_step (pubkeyIsZero_eq _ _)
    (bind_step (fieldRun Market.realizedPool hM) ?_))
  rw [hPool, ite_eq_right (by decide)]
  refine bind_step (fieldRun Market.status hM) ?_
  rw [hSt, ite_eq_left (by decide)]
  refine bind_step rfl ?_
  rw [hRewEq, decide_eq_true rfl]
  simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  refine bind_step (pubkeyIsZero_eq _ _) ?_
  generalize (decide (readPubkey s1 (Market.ptr_bufferAuth m) = Pubkey.zero)) = b3
  cases b3
  · simp [s1]
  · simp only [Bool.not_true, Bool.not_false, ↓reduceIte]
    refine bind_step (fieldRun Market.buffer hM1) ?_
    dsimp only
    rw [hBuf, ite_eq_right (by decide)]
    rfl

/-- Constructive `Core.dispatch` Op 16 (`ResolveMarket`) when `totalPosPnl = realizedPool = buffer = 0`
and `rewardRecipient = Pubkey.zero` (works for arbitrary `insurance ≥ 0` and `insFronted > 0`). -/
theorem op16_resolveMarket_zero_pool_dispatch (c : Chain) (pid dexKey mktKey : Pubkey)
    (d m : ChainAcct) (distinct : dexKey ≠ mktKey) (hd : c.accts dexKey = some d)
    (hm : c.accts mktKey = some m) (do' : d.owner = pid) (mo : m.owner = pid)
    (ds : d.data.size = Dex.size.toNat) (ms : m.data.size = Market.size.toNat)
    (dm : (Dex.readBytes d.data).magic = MAGIC_DEX)
    (mm : (Market.readBytes m.data).magic = MAGIC_MARKET)
    (linked : (Market.readBytes m.data).dex = dexKey)
    (wind : (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (ol : (Market.readBytes m.data).oiLong = 0) (os : (Market.readBytes m.data).oiShort = 0)
    (rl : (Market.readBytes m.data).rawBasisLong = 0)
    (rs : (Market.readBytes m.data).rawBasisShort = 0)
    (flat : (Market.readBytes m.data).activeLegs = 0)
    (pnl0 : (Market.readBytes m.data).totalPosPnl = 0)
    (pool0 : (Market.readBytes m.data).realizedPool = 0)
    (buf0 : (Market.readBytes m.data).buffer = 0)
    (rew0 : (Market.readBytes m.data).rewardRecipient = Pubkey.zero)
    (bounds : AgaveTxBounds c (resolveMetas dexKey mktKey) [] resolveIx) :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c (resolveMetas dexKey mktKey) [] resolveIx pid) = .ok () t ∧
      let post := commitTx c (resolveMetas dexKey mktKey) [] t
      ∃ d' m', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ d'.owner = pid ∧ m'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧
        Dex.readBytes d'.data = Dex.readBytes d.data ∧
        Market.readBytes m'.data =
          { Market.readBytes m.data with
            status := STATUS_RESOLVED, resolvedNum := 0, resolvedDen := 0, insFronted := 0 } := by
  let b : TxSlotBundle c (resolveMetas dexKey mktKey) [] resolveIx pid 2 :=
    AgaveConstructiveStep.ofBounds bounds (by simp [resolveMetas, distinct])
  have wk (i : Fin 2) : metaIsWritable (resolveMetas dexKey mktKey) (b.key i) = true :=
    ChainLiveness.metaIsWritable_of_getElem (resolveMetas dexKey mktKey) i.isLt
      (match i with | ⟨0, _⟩ | ⟨1, _⟩ => rfl)
  obtain ⟨omD, dspan, dsLe⟩ := slot_prep_c b 0 rfl hd do' ds (by decide) dm
  obtain ⟨omM, mspan, msLe⟩ := slot_prep_c b 1 rfl hm mo ms (by decide) mm
  have preD : Dex.readBytes d.data = Dex.read b.sPre (b.dataPtr 0) :=
    read_pre_c (svm_codec Dex) b (i := 0) rfl hd dsLe
  have preM : Market.readBytes m.data = Market.read b.sPre (b.dataPtr 1) :=
    read_pre_c (svm_codec Market) b (i := 1) rfl hm msLe
  let D := Dex.readBytes d.data
  let M := Market.readBytes m.data
  have hNum : (if M.realizedPool < M.totalPosPnl then M.realizedPool else M.totalPosPnl) = 0 := by
    rw [pnl0]
    simp
  let s1 := b.sPre.writeU64 (b.dataPtr 1 + Market.resolvedNumOff) 0
  let s2 := s1.writeU64 (b.dataPtr 1 + Market.resolvedDenOff) 0
  let s3 := s2.writeU8 (b.dataPtr 1 + Market.statusOff) STATUS_RESOLVED
  let s4 := s3.writeU64 (b.dataPtr 1 + Market.insFrontedOff) 0
  obtain ⟨rd1, w1⟩ := Market.read_after_set_resolvedNum (b.dataPtr 1) 0 b.sPre s1 mspan rfl
  obtain ⟨rd2, w2⟩ := Market.read_after_set_resolvedDen (b.dataPtr 1) 0 s1 s2 mspan rfl
  obtain ⟨rd3, w3⟩ := Market.read_after_set_status (b.dataPtr 1) STATUS_RESOLVED s2 s3 mspan rfl
  obtain ⟨rd4, w4⟩ := Market.read_after_set_insFronted (b.dataPtr 1) 0 s3 s4 mspan rfl
  have rM4 : Market.read s4 (b.dataPtr 1) =
      { M with status := STATUS_RESOLVED, resolvedNum := 0, resolvedDen := 0, insFronted := 0 } := by
    rw [rd4, rd3, rd2, rd1, ← preM]
  have disjDM : ∀ x, inSpan (b.dataPtr 0) Dex.size x → inSpan (b.dataPtr 1) Market.size x → False := by
    have hAv := Avoids.clean_slot (b := b) (i := (0 : Fin 2)) (dirty := [(1 : Fin 2)])
      (slot_data_span (i := (0 : Fin 2)) rfl (Nat.le_trans dsLe (Nat.le_add_right ..))) rfl (by decide)
    intro x h0 h1
    exact hAv x h0 (in_dirtyData_base (b := b) (dirty := [(1 : Fin 2)]) (i := (1 : Fin 2)) (by simp) rfl
      (Nat.le_trans msLe (Nat.le_add_right ..)) h1)
  have mf4M : MemStackOr b.sPre s4 (inSpan (b.dataPtr 1) Market.size) :=
    ((struct_frame_span mspan (by decide) w1 fun _ h => h).trans_same
      (struct_frame_span mspan (by decide) w2 fun _ h => h)).trans_same
      ((struct_frame_span mspan (by decide) w3 fun _ h => h).trans_same
        (struct_frame_span mspan (by decide) w4 fun _ h => h))
  have rD4 : Dex.read s4 (b.dataPtr 0) = D :=
    (Dex.read_eq_of_memStackOr dspan mf4M (fun _ hx hy => disjDM _ hx hy)).trans preD.symm
  obtain ⟨s5, hs5, rD5, rM5, mf5⟩ :=
    sweep_zero_pool_no_rew dspan mspan disjDM rD4 rM4 pnl0 rfl pool0 buf0 rew0
  have dirtyF : MemStackOr b.sPre s5 (dirtyData b [(0 : Fin 2), (1 : Fin 2)]) :=
    (mf4M.trans_same mf5).weaken fun _ hx =>
      in_dirtyData_base (b := b) (dirty := [(0 : Fin 2), (1 : Fin 2)]) (i := (1 : Fin 2)) (by simp) rfl
        (Nat.le_trans msLe (Nat.le_add_right ..)) hx
  have hRun : Core.SimpleOps.handleResolveMarket ACC_MEM_LO b.sPre = .ok () s5 := by
    unfold Core.SimpleOps.handleResolveMarket
    refine bind_step (bind_step (fwd_unpack2 b _ (by decide) (fun _ _ => rfl)).run <|
      bind_step (writable b (i := 0) rfl (wk 0)) (bind_step (writable b (i := 1) rfl (wk 1)) rfl)) <|
      bind_step omD <| bind_step omM <| bind_step ((Market.require_dex_ok_iff ..).mpr
        ⟨(congrArg Market.dex preM).symm.trans (linked.trans (b.lift_read_keyPtr (i := 0) rfl).symm), rfl⟩) <|
      bind_step (fieldRun Market.status preM.symm) <| bind_step (guard (beq_iff_eq.mpr wind)) <|
      bind_step (fieldRun Market.oiLong preM.symm) <| bind_step (fieldRun Market.oiShort preM.symm) <|
      bind_step (fieldRun Market.rawBasisLong preM.symm) <|
      bind_step (fieldRun Market.rawBasisShort preM.symm) <|
      bind_step (fieldRun Market.activeLegs preM.symm) <|
      bind_step (guard (by simp [ol, os, rl, rs, flat])) <|
      bind_step (fieldRun Market.realizedPool preM.symm) <|
      bind_step (fieldRun Market.totalPosPnl preM.symm) ?_
    rw [hNum, pnl0]
    exact bind_step rfl (bind_step rfl (bind_step rfl (bind_step rfl hs5)))
  obtain ⟨d', hd', dOwn, dSz, _, dRead⟩ :=
    Dex.readBytes_commitTx b rfl dirtyF (rfl : b.nonDup 0 = true) hd (Nat.le_of_eq ds.symm) (wk 0)
  obtain ⟨m', hm', mOwn, mSz, _, mRead⟩ :=
    Market.readBytes_commitTx b rfl dirtyF (rfl : b.nonDup 1 = true) hm (Nat.le_of_eq ms.symm) (wk 1)
  exact ⟨s5, (route_serialized bounds (by decide)).trans hRun, d', m', hd', hm', dOwn.trans do', mOwn.trans mo,
    slot_acct b (i := 0) hd ▸ dSz, slot_acct b (i := 1) hm ▸ mSz, dRead.trans rD5, mRead.trans rM5⟩

#print axioms op16_resolveMarket_zero_pool_dispatch

end Percolator.Verify.AbstractResolveDebtWitnessEndC

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtWitnessEndC."
