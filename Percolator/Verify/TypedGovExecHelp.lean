import Percolator.Verify.TypedGovPdaExec

/-!
# Shared Constructive Bundle Helpers for Governance & Incentives Execution

Provides `checkSized_bundle`, `dirty_inSlot`, `keyPtr_bounds`, `dataPtr_spanValid`,
`commitTx_struct_readback`, `commitTx_clean_of_dataWrites`, `MemStackOr` write-span
constructors, and `checkedAdd64_ok`. Shared by `TypedGovCastVoteExists`,
`TypedGovFinPropExists`, `AbstractGovFreshLockExists`, and `TypedIncPoolExec`.
-/

namespace Percolator.Verify.TypedGovExecHelp

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule
open Percolator.Verify.AbstractGovUnlockLayout Percolator.Verify.AbstractGovUnlockPrims

theorem checkSized_bundle {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} (nd : b.nonDup i = true) {sz : UInt64}
    (hWrt : metaIsWritable metas (b.key i) = true) (hOwn : (b.acct i).owner = pid)
    (hSz : (b.acct i).data.size = sz.toNat) :
    checkSized (b.slotPtr i.val) b.progIdPtr sz b.sPre = .ok () b.sPre := by
  have hHdr := slotHeader b nd
  have hPid : readPubkey b.sPre b.progIdPtr = pid := serializeTx_progId_eq c metas sg ix pid b.hB
  have hPk : pubkeyEq (AccountView.ownerPtr (b.slotPtr i.val)) b.progIdPtr b.sPre = .ok true b.sPre :=
    (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨by simp [hHdr.owner, hPid, hOwn], rfl⟩
  have hSzEq : UInt64.ofNat (b.acct i).data.size = sz := by rw [hSz, UInt64.ofNat_toNat]
  have hW : AccountView.isWritable (b.slotPtr i.val) b.sPre = .ok true b.sPre := by
    have h := hHdr.isWritable
    rw [hWrt] at h
    exact h
  unfold checkSized
  apply bind_step (requireNonDup_bundle b nd GErr.aliased)
  apply bind_step hW
  apply req_step rfl
  apply bind_step hPk
  apply req_step rfl
  apply bind_step hHdr.dataLen
  simp [SolanaM.require, SolanaM.pure, hSzEq]

theorem dirty_inSlot {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} (nd : b.nonDup i = true) {off w : UInt64}
    (hFit : off.toNat + w.toNat ≤ (b.acct i).data.size) {x : Ptr}
    (hx : inSpan (b.dataPtr i.val + off) w x) :
    inSpanNat (b.dataPtr i.val) ((b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat) x := by
  have hInfo := b.slot_info nd
  have hD := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by
    have := hInfo.2.1
    omega)
  have hAdd := u64_add_toNat_noWrap (a := b.dataPtr i.val) (b := off) (by
    change (AccountView.dataPtr (b.slotPtr i.val)).toNat + off.toNat < 2 ^ 64
    rw [hD]
    have := hInfo.2.1
    omega)
  unfold inSpanNat
  unfold inSpan at hx
  change (AccountView.dataPtr (b.slotPtr i.val) + off).toNat =
    (AccountView.dataPtr (b.slotPtr i.val)).toNat + off.toNat at hAdd
  change (AccountView.dataPtr (b.slotPtr i.val) + off).toNat ≤ x.toNat ∧
    x.toNat < (AccountView.dataPtr (b.slotPtr i.val) + off).toNat + w.toNat at hx
  change (AccountView.dataPtr (b.slotPtr i.val)).toNat ≤ x.toNat ∧
    x.toNat < (AccountView.dataPtr (b.slotPtr i.val)).toNat + _
  rw [hD] at hAdd ⊢
  omega

theorem keyPtr_bounds {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} (nd : b.nonDup i = true) :
    ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr i.val)).toNat ∧
    (AccountView.keyPtr (b.slotPtr i.val)).toNat + 32 < 2 ^ 64 := by
  have hInfo := b.slot_info nd
  have h8 : ABI.accKeyOffset.toNat = 8 := rfl
  have hAdd : (AccountView.keyPtr (b.slotPtr i.val)).toNat = (b.slotPtr i.val).toNat + 8 := by
    rw [AccountView.keyPtr, u64_add_toNat_noWrap (by
      have := hInfo.2.1
      omega), h8]
  exact ⟨by
    have := hInfo.1
    omega, by
    have := hInfo.2.1
    omega⟩

theorem dataPtr_spanValid {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} (nd : b.nonDup i = true) {sz : UInt64}
    (hSz : (b.acct i).data.size = sz.toNat) :
    SpanValid (b.dataPtr i.val) sz := by
  have hv : SpanValid (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size) :=
    (b.slot_spanValid nd).1
  rw [hSz, UInt64.ofNat_toNat] at hv
  exact hv

theorem memStackOr_writeU8_in {s : SvmState} {base off sz : UInt64} {v : UInt8}
    (hSp : SpanValid base sz) (hFit : off.toNat + 1 ≤ sz.toNat) :
    MemStackOr s (s.writeU8 (base + off) v) (inSpan base sz) := by
  have hAdd := u64_add_toNat_noWrap (a := base) (b := off) (by
    have := hSp.2
    omega)
  intro x hx
  have hNe : x ≠ base + off := fun e => hx (Or.inr (by
    unfold inSpan
    rw [e, hAdd]
    omega))
  simp [SvmState.writeU8, hNe]

theorem memStackOr_writeU32_in {s : SvmState} {base off sz : UInt64} {v : UInt32}
    (hSp : SpanValid base sz) (hFit : off.toNat + 4 ≤ sz.toNat) :
    MemStackOr s (s.writeU32 (base + off) v) (inSpan base sz) := by
  have hS := hSp.2
  have hAdd := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
  intro x hx
  exact mem_writeU32_outside s (base + off) x v (by omega) fun hin => hx (Or.inr (by
    unfold inSpan at hin ⊢
    rw [hAdd, show (4 : UInt64).toNat = 4 from rfl] at hin
    omega))

theorem memStackOr_writeU64_in {s : SvmState} {base off sz : UInt64} {v : UInt64}
    (hSp : SpanValid base sz) (hFit : off.toNat + 8 ≤ sz.toNat) :
    MemStackOr s (s.writeU64 (base + off) v) (inSpan base sz) := by
  have hS := hSp.2
  have hAdd := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
  intro x hx
  exact mem_writeU64_outside_span s (base + off) x v (by omega) fun hin => hx (Or.inr (by
    unfold inSpan at hin ⊢
    rw [hAdd, show (8 : UInt64).toNat = 8 from rfl] at hin
    omega))

theorem memStackOr_trans_same {s1 s2 s3 : SvmState} {P : UInt64 → Prop}
    (h1 : MemStackOr s1 s2 P) (h2 : MemStackOr s2 s3 P) : MemStackOr s1 s3 P :=
  fun x hx => (h2 x hx).trans (h1 x hx)

theorem memStackOr_writePubkey_in {s : SvmState} {base off sz : UInt64} {v : Pubkey}
    (hSp : SpanValid base sz) (hFit : off.toNat + 32 ≤ sz.toNat) :
    MemStackOr s (writePubkey s (base + off) v) (inSpan base sz) := by
  have hS := hSp.2
  have hAdd := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hStep : ∀ (st : SvmState) (d w : UInt64), d.toNat + 8 ≤ 32 →
      MemStackOr st (st.writeU64 (base + off + d) w) (inSpan base sz) := fun st d w hd x hx => by
    have ha := u64_add_toNat_noWrap (a := base + off) (b := d) (by omega)
    exact mem_writeU64_outside_span st (base + off + d) x w (by omega) fun hin => hx (Or.inr (by
      unfold inSpan at hin ⊢
      rw [ha, h8] at hin
      omega))
  let s1 := s.writeU64 (base + off) v.w0
  let s2 := s1.writeU64 (base + off + 8) v.w1
  let s3 := s2.writeU64 (base + off + 16) v.w2
  exact memStackOr_trans_same (memStackOr_writeU64_in (off := off) hSp (by omega))
    (memStackOr_trans_same (hStep s1 8 v.w1 (by decide))
      (memStackOr_trans_same (hStep s2 16 v.w2 (by decide)) (hStep s3 24 v.w3 (by decide))))

theorem accUnchanged_of_disj {s1 s2 : SvmState} {p1 w1 p2 w2 : UInt64}
    (hSp : SpanValid p1 w1) (hDisj : spansDisjoint p1 w1 p2 w2)
    (hFr : MemStackOr s1 s2 (inSpan p2 w2)) :
    AccMemUnchanged s1 s2 p1 w1 := fun x hx => by
  refine (hFr x ?_).symm
  intro hBad
  rcases hBad with hSt | hIn2
  · unfold inSpan at hx
    have := hSp.1
    omega
  · unfold spansDisjoint at hDisj
    unfold inSpan at hx hIn2
    omega

theorem checkedAdd64_ok {a b : UInt64} {s : SvmState} (hFit : a.toNat + b.toNat < 2 ^ 64) :
    checkedAdd64 a b s = .ok (a + b) s := by
  have hN : (a + b).toNat = a.toNat + b.toNat := u64_add_toNat_noWrap hFit
  have hLe : a ≤ a + b := UInt64.le_iff_toNat_le.mpr (by omega)
  unfold checkedAdd64
  simp [Functor.map, SolanaM.require, SolanaM.bind, SolanaM.pure, hLe]

theorem commitTx_struct_readback {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {sPost : SvmState} {dirty : List Nat} (hFr : MemStackOr b.sPre sPost (b.inDirtyDataSlots dirty))
    {i : Fin n} (nd : b.nonDup i = true) {oldAcct : ChainAcct}
    (hOld : c.accts (b.key i) = some oldAcct) (hWrt : metaIsWritable metas (b.key i) = true)
    {α : Type} (codec : TypedStructCodec α) (hSz : oldAcct.data.size = codec.size.toNat) :
    let c' := commitTx c metas sg sPost
    (c'.accts (b.key i)).isSome = true ∧
    (c'.acctOrEmpty (b.key i)).owner = oldAcct.owner ∧
    (c'.acctOrEmpty (b.key i)).data.size = oldAcct.data.size ∧
    codec.readBytes (c'.acctOrEmpty (b.key i)).data = codec.read sPost (b.dataPtr i.val) := by
  obtain ⟨a', ha', hOwn', hSz', -, hByte, -, -, -, -⟩ :=
    b.commitTx_dirty_readback_of_dataWrites rfl hFr nd hOld hWrt
  have hAcctSz : (b.acct i).data.size = codec.size.toNat := by
    change (c.acctOrEmpty (b.key i)).data.size = codec.size.toNat
    unfold Chain.acctOrEmpty
    rw [hOld]
    exact hSz
  have hSp := dataPtr_spanValid b nd hAcctSz
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ha']
    rfl
  · unfold Chain.acctOrEmpty
    rw [ha']
    exact hOwn'
  · unfold Chain.acctOrEmpty
    rw [ha']
    exact hSz'
  unfold Chain.acctOrEmpty
  rw [ha']
  exact codec.readBytes_eq hSp fun k hk => hByte k (by omega)

theorem progIdPtr_bounds {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) :
    ACC_MEM_LO.toNat ≤ b.progIdPtr.toNat ∧ b.progIdPtr.toNat + 32 < 2 ^ 64 := by
  have hB : ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 + ix.size + 32 < 2 ^ 64 := b.hB.2.2
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hAfter : (afterAccsPtr ACC_MEM_LO b.specs).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs :=
    b.validInput.accPtr_toNat (Nat.le_refl b.specs.length)
  have hIx : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hA3 : (afterAccsPtr ACC_MEM_LO b.specs + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 := by
    rw [u64_add_toNat_noWrap (by omega), hAfter, h8]
  have hP : b.progIdPtr.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 + ix.size := by
    unfold TxSlotBundle.progIdPtr
    rw [u64_add_toNat_noWrap (by omega), hA3, hIx]
  omega

theorem commitTx_clean_of_dataWrites {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {sPost : SvmState} {dirty : List Nat} (hFr : MemStackOr b.sPre sPost (b.inDirtyDataSlots dirty))
    {key : Pubkey} (hNotDirty : ∀ i : Fin n, b.nonDup i = true → b.key i = key → i.val ∉ dirty)
    (hNotNewWrt : c.accts key = none → metaIsWritable metas key = false) :
    (commitTx c metas sg sPost).accts key = c.accts key :=
  b.commitTx_untouched_of_memStackOr rfl
    (hFr.weaken fun _ hx => b.inDirtyDataSlots_sub_inDirtySlots hx) hNotDirty hNotNewWrt

end Percolator.Verify.TypedGovExecHelp

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedGovExecHelp."
