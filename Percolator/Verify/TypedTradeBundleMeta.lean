import Percolator.Verify.TypedDepositStep
import Percolator.Verify.TypedTradeOpenBody
import LeanSVM.Verify.Hygiene

/-!
Shared 6-account Op 11 (`Trade`) `TxSlotBundle` framing helpers (`trade_quad_dirty`,
`trade_quadFrame`, `trade_bundle_mkt_meta`) reused by both open (`mode = 0`) and close (`mode = 2`).
-/

namespace Percolator.Verify.TypedTradeBundleMeta

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DoStep LeanSVM.Verify.TxForward LeanSVM.Verify.TxBuilderAuto
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedLiqForwardHelpers Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedLiqMode1Exists Percolator.Verify.TypedDepositStep
open Percolator.Verify.TypedTradeChainHelpers

/-- Constructs `QuadFrame` for slots `(0, 1, 2, 4)` of any 6-account Op 11 `TxSlotBundle`. -/
theorem trade_quadFrame {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c metas signers ix pid 6) (nd : ∀ i : Fin 6, b.nonDup i = true)
    (g0 : Dex.size.toNat ≤ (b.acct 0).data.size) (g1 : Market.size.toNat ≤ (b.acct 1).data.size)
    (g2 : PflOff.size.toNat ≤ (b.acct 2).data.size) (g4 : PflOff.size.toNat ≤ (b.acct 4).data.size) :
    QuadFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4) :=
  ⟨⟨slot_dataSpan b (nd 0) g0, slot_dataSpan b (nd 1) g1, slot_dataSpan b (nd 2) g2,
    slot_dataDisj b (by decide : (0 : Fin 6) ≠ 1) (nd 0) (nd 1) g0 g1,
    slot_dataDisj b (by decide : (0 : Fin 6) ≠ 2) (nd 0) (nd 2) g0 g2,
    slot_dataDisj b (by decide : (1 : Fin 6) ≠ 2) (nd 1) (nd 2) g1 g2⟩,
   ⟨slot_dataSpan b (nd 0) g0, slot_dataSpan b (nd 1) g1, slot_dataSpan b (nd 4) g4,
    slot_dataDisj b (by decide : (0 : Fin 6) ≠ 1) (nd 0) (nd 1) g0 g1,
    slot_dataDisj b (by decide : (0 : Fin 6) ≠ 4) (nd 0) (nd 4) g0 g4,
    slot_dataDisj b (by decide : (1 : Fin 6) ≠ 4) (nd 1) (nd 4) g1 g4⟩,
   slot_dataDisj b (by decide : (2 : Fin 6) ≠ 4) (nd 2) (nd 4) g2 g4⟩

/-- Converts `Below sArgs u (QuadWall ...)` into `MemStackOr b.sPre u (dirtyData b [0, 1, 2, 4])`
for any 6-account Op 11 `TxSlotBundle`. -/
theorem trade_quad_dirty {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sArgs u : SvmState}
    (b : TxSlotBundle c metas signers ix pid 6) (nd : ∀ i : Fin 6, b.nonDup i = true)
    (g0 : Dex.size.toNat ≤ (b.acct 0).data.size) (g1 : Market.size.toNat ≤ (b.acct 1).data.size)
    (g2 : PflOff.size.toNat ≤ (b.acct 2).data.size) (g4 : PflOff.size.toNat ≤ (b.acct 4).data.size)
    (hSt : MemStackOr b.sPre sArgs (fun _ => False)) (hSp : sArgs.stackSp = STACK_MEM_HI - 88)
    (hB : Below sArgs u (QuadWall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4))) :
    MemStackOr b.sPre u (dirtyData b [0, 1, 2, 4]) := by
  have hQuad : MemStackOr sArgs u (dirtyData b [0, 1, 2, 4]) := by
    have hM := hB.1.to_memStackOr (hSp ▸ by decide)
    refine hM.weaken fun x hx => ?_
    rcases hx with hd | hm | hl | hs
    · exact in_dirtyData_base (i := (0 : Fin 6)) (by decide) (nd 0) (Nat.le_trans g0 (Nat.le_add_right ..)) hd
    · exact in_dirtyData_base (i := (1 : Fin 6)) (by decide) (nd 1) (Nat.le_trans g1 (Nat.le_add_right ..)) hm
    · exact in_dirtyData_base (i := (2 : Fin 6)) (by decide) (nd 2) (Nat.le_trans g2 (Nat.le_add_right ..)) hl
    · exact in_dirtyData_base (i := (4 : Fin 6)) (by decide) (nd 4) (Nat.le_trans g4 (Nat.le_add_right ..)) hs
  exact (hSt.weaken fun _ h => h.elim).trans_same hQuad

/-- Shared header/key/owner/dataLen/progId disjointness and preservation facts for slot 1 (`mkt`)
in any 6-account Op 11 `TxSlotBundle`. -/
theorem trade_bundle_mkt_meta {c : Chain}
    {pid dexKey mktKey pflLKey ownerLKey pflSKey ownerSKey : Pubkey}
    {d m fL fS : ChainAcct} {mode : UInt8} {qty execPrice : UInt64} {sArgs : SvmState}
    (b : TxSlotBundle c (tradeMetas dexKey mktKey pflLKey ownerLKey pflSKey ownerSKey)
      [ownerLKey, ownerSKey] (tradeIx mode qty execPrice) pid 6)
    (nd : ∀ i : Fin 6, b.nonDup i = true)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hfL : c.accts pflLKey = some fL) (hfS : c.accts pflSKey = some fS)
    (mOwn : m.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      fL.data.size = portfolioLayout.totalSize.toNat ∧
      fS.data.size = portfolioLayout.totalSize.toNat)
    (hSt : MemStackOr b.sPre sArgs (fun _ => False)) (hSp : sArgs.stackSp = STACK_MEM_HI - 88) :
    b.slotPtr 1 ≠ 0 ∧ AccountView.dataPtr (b.slotPtr 1) = b.dataPtr 1 ∧
    SpanValid (AccountView.keyPtr (b.slotPtr 1)) 32 ∧
    spansDisjoint (AccountView.keyPtr (b.slotPtr 1)) 32 (b.dataPtr 2) PflOff.size ∧
    spansDisjoint (AccountView.keyPtr (b.slotPtr 1)) 32 (b.dataPtr 4) PflOff.size ∧
    ∀ u, Below sArgs u (QuadWall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4)) →
      readPubkey u (AccountView.keyPtr (b.slotPtr 1)) = mktKey ∧
      readPubkey u (AccountView.ownerPtr (b.slotPtr 1)) = readPubkey u b.progIdPtr ∧
      u.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = Market.size := by
  have a0 := slot_acct b (i := 0) hd
  have a1 := slot_acct b (i := 1) hm
  have a2 := slot_acct b (i := 2) hfL
  have a4 := slot_acct b (i := 4) hfS
  have g0 : Dex.size.toNat ≤ (b.acct 0).data.size := a0 ▸ Nat.le_of_eq size.1.symm
  have g1 : Market.size.toNat ≤ (b.acct 1).data.size := a1 ▸ Nat.le_of_eq size.2.1.symm
  have g2 : PflOff.size.toNat ≤ (b.acct 2).data.size := a2 ▸ Nat.le_of_eq size.2.2.1.symm
  have g4 : PflOff.size.toNat ≤ (b.acct 4).data.size := a4 ▸ Nat.le_of_eq size.2.2.2.symm
  have h1V : (1 : Fin 6).val = 1 := rfl
  have hInfo1 := b.slot_info (i := 1) (nd 1)
  rw [h1V] at hInfo1
  have h1Lo : STACK_MEM_HI.toNat ≤ (b.slotPtr 1).toNat := by
    have := hInfo1.1
    have hCmp : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    omega
  have hHdrSpan : SpanValid (b.slotPtr 1) 88 := ⟨h1Lo, by
    have := hInfo1.2.1
    have h88 : (88 : UInt64).toNat = 88 := rfl
    omega⟩
  have hKeySpan : SpanValid (AccountView.keyPtr (b.slotPtr 1)) 32 := by
    change SpanValid (b.slotPtr 1 + 8) 32
    have h2 := hHdrSpan.2
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h88 : (88 : UInt64).toNat = 88 := rfl
    rw [SpanValid, u64_add_toNat_noWrap (by omega)]
    exact ⟨by omega, by omega⟩
  have hHdrDisj (i : Fin 6) (hi : i ≠ 1) (gi : PflOff.size.toNat ≤ (b.acct i).data.size) :
      spansDisjoint (AccountView.keyPtr (b.slotPtr 1)) 32 (b.dataPtr i) PflOff.size := by
    have h2 := hHdrSpan.2
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hK : (AccountView.keyPtr (b.slotPtr 1)).toNat = (b.slotPtr 1).toNat + 8 := by
      change (b.slotPtr 1 + 8).toNat = _
      rw [u64_add_toNat_noWrap (by omega), h8]
    have hJ := (b.slot_info (i := i) (nd i)).2.1
    have hDp : (b.dataPtr i).toNat = (b.slotPtr i).toNat + 88 :=
      dataPtr_toNat_of_lt (by omega)
    have h1V : (1 : Fin 6).val = 1 := rfl
    rcases slotDisjoint (b := b) hi.symm (nd 1) (nd i) with h | h
    · rw [h1V] at h
      exact Or.inl (by omega)
    · rw [h1V] at h
      exact Or.inr (by omega)
  have hHdrNotDirty {x : Ptr} (hx : inSpan (b.slotPtr 1) 88 x) : ¬ dirtyData b [0, 1, 2, 4] x := by
    rintro ⟨j, _, hj, hIn⟩
    have hJ := (b.slot_info hj).2.1
    have hPtr : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
      dataPtr_toNat_of_lt (by omega)
    have h88 : (88 : UInt64).toNat = 88 := rfl
    unfold inSpan at hx
    unfold inSpanNat at hIn
    rw [hPtr] at hIn
    by_cases hEq : (1 : Fin 6) = j
    · subst hEq
      have h1V : (1 : Fin 6).val = 1 := rfl
      rw [h1V] at hIn
      omega
    · have h1V : (1 : Fin 6).val = 1 := rfl
      rcases slotDisjoint (b := b) hEq (nd 1) hj with h | h
      · rw [h1V] at h
        omega
      · rw [h1V] at h
        omega
  have hProgSpan : SpanValid b.progIdPtr 32 := by
    have hP := serializeTx_nonDup_disj_progId c _ _ _ pid b.hB (j := 1)
      (Nat.lt_of_lt_of_le (by decide : 1 < 6) b.hLen) (b.hNonDup 1 (nd 1))
    change (b.slotPtr 1).toNat + 88 + (b.acct 1).data.size + ABI.maxPermittedDataIncrease.toNat ≤
      b.progIdPtr.toNat ∧ b.progIdPtr.toNat + 32 < 2 ^ 64 at hP
    have h32 : (32 : UInt64).toNat = 32 := rfl
    exact ⟨by omega, by omega⟩
  have hProgNotDirty {x : Ptr} (hx : inSpan b.progIdPtr 32 x) : ¬ dirtyData b [0, 1, 2, 4] x := by
    rintro ⟨j, _, hj, hIn⟩
    have hP := serializeTx_nonDup_disj_progId c _ _ _ pid b.hB (j := j.val)
      (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j hj)
    change (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat ≤
      b.progIdPtr.toNat ∧ b.progIdPtr.toNat + 32 < 2 ^ 64 at hP
    have hJ := (b.slot_info hj).2.1
    have hPtr : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
      dataPtr_toNat_of_lt (by omega)
    unfold inSpan at hx
    unfold inSpanNat at hIn
    rw [hPtr] at hIn
    have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    omega
  have hNz1 : b.slotPtr 1 ≠ 0 := by
    intro hZ
    rw [hZ, UInt64.toNat_zero] at h1Lo
    exact absurd h1Lo (by decide)
  refine ⟨hNz1, rfl, hKeySpan, hHdrDisj 2 (by decide) g2, hHdrDisj 4 (by decide) g4, fun u hB => ?_⟩
  have hDty := trade_quad_dirty b nd g0 g1 g2 g4 hSt hSp hB
  have hAgrHdr := hDty.accMemUnchanged hHdrSpan (fun _ hx => hHdrNotDirty hx)
  have hAgrProg := hDty.accMemUnchanged hProgSpan (fun _ hx => hProgNotDirty hx)
  have hKeyEq : readPubkey u (AccountView.keyPtr (b.slotPtr 1)) = mktKey := by
    have hEq := readPubkey_eq_of_mem_agree (Nat.le_of_lt hKeySpan.2) fun x hx =>
      (hAgrHdr x (hHdrSpan.inSpan_sub (off := 8) (w := 32) (by decide) hx)).symm
    exact hEq.trans (b.lift_read_keyPtr (i := 1) (nd 1))
  have hOwnSpan : SpanValid (AccountView.ownerPtr (b.slotPtr 1)) 32 := by
    change SpanValid (b.slotPtr 1 + 40) 32
    have h2 := hHdrSpan.2
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h88 : (88 : UInt64).toNat = 88 := rfl
    rw [SpanValid, u64_add_toNat_noWrap (by omega)]
    exact ⟨by omega, by omega⟩
  have hOwnEq : readPubkey u (AccountView.ownerPtr (b.slotPtr 1)) = readPubkey u b.progIdPtr := by
    have h1 := readPubkey_eq_of_mem_agree (Nat.le_of_lt hOwnSpan.2) fun x hx =>
      (hAgrHdr x (hHdrSpan.inSpan_sub (off := 40) (w := 32) (by decide) hx)).symm
    have h2 := readPubkey_eq_of_mem_agree (Nat.le_of_lt hProgSpan.2) fun x hx =>
      (hAgrProg x hx).symm
    have hPre : readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr 1)) = readPubkey b.sPre b.progIdPtr :=
      ((slotFacts b (k := 1) (by decide) (nd 1)).owner).trans
        ((congrArg ChainAcct.owner a1).trans
          (mOwn.trans (serializeTx_progId_eq c _ _ _ pid b.hB).symm))
    exact h1.trans (hPre.trans h2.symm)
  have hSzEq : u.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = Market.size := by
    have hU := hAgrHdr.readU64 hHdrSpan (off := ABI.accDataLenOffset) (by decide)
    have hPre := (slotFacts b (k := 1) (by decide) (nd 1)).dataLen
    exact hU.symm.trans (hPre.trans (by
      change UInt64.ofNat (b.acct 1).data.size = Market.size
      rw [a1, size.2.1]
      rfl))
  exact ⟨hKeyEq, hOwnEq, hSzEq⟩

#print axioms trade_quadFrame
#print axioms trade_quad_dirty
#print axioms trade_bundle_mkt_meta

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedTradeBundleMeta."

end Percolator.Verify.TypedTradeBundleMeta
