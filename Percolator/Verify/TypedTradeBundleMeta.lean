import Percolator.Verify.TypedDepositStep
import Percolator.Verify.TypedTradeOpenBody
import Percolator.Verify.TypedTradePrefixRun
import LeanSVM.Verify.Hygiene

/-!
Shared 6-account Op 11 (`Trade`) `TxSlotBundle` framing helpers (`trade_quad_dirty`,
`trade_quadFrame`, `trade_bundle_mkt_meta`, `op11_trade_of_core`) reused by both open (`mode = 0`)
and close (`mode = 2`).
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
open Percolator.Verify.AbstractLiqMode1ExistsB Percolator.Verify.TypedDepositStep
open Percolator.Verify.TypedTradeChainHelpers Percolator.Verify.TypedTradePrefixRun
open Percolator.Verify.TypedOutageExit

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

/-- Generic constructive Op 11 (`Trade`) chain-commit driver parametric in `mode < 4` and the
`tradeCore` execution witness, shared by `TypedTradeOpenChain` and `TypedTradeCloseChain`. -/
theorem op11_trade_of_core {c : Chain}
    {pid dexKey mktKey pflLKey ownerLKey pflRKey ownerRKey : Pubkey}
    {d m fL fR : ChainAcct} {mode : UInt8} {qty : UInt64}
    {D' : Dex} {M' : Market} {HL' HR' : PortfolioHeader} {LL0' LR0' restLeg : Leg}
    (bounds : AgaveTxBounds c (tradeMetas dexKey mktKey pflLKey ownerLKey pflRKey ownerRKey)
      [ownerLKey, ownerRKey] (tradeIx mode qty (Market.readBytes m.data).markPrice))
    (distinct : [dexKey, mktKey, pflLKey, ownerLKey, pflRKey, ownerRKey].Nodup)
    (hMode : mode < 4)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hfL : c.accts pflLKey = some fL) (hfR : c.accts pflRKey = some fR)
    (owner : d.owner = pid ∧ m.owner = pid ∧ fL.owner = pid ∧ fR.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      fL.data.size = portfolioLayout.totalSize.toNat ∧
      fR.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes fL.data).magic = MAGIC_PORTFOLIO ∧
      (PortfolioHeader.readBytes fR.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fL.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fR.data).dex = dexKey ∧
      (PortfolioHeader.readBytes fL.data).owner = ownerLKey ∧
      (PortfolioHeader.readBytes fR.data).owner = ownerRKey)
    (pxCap : (Market.readBytes m.data).markPrice ≤ MAX_PRICE)
    (hCoreStep : ∀ (b : TxSlotBundle c (tradeMetas dexKey mktKey pflLKey ownerLKey pflRKey ownerRKey)
        [ownerLKey, ownerRKey] (tradeIx mode qty (Market.readBytes m.data).markPrice) pid 6)
        (sArgs : SvmState),
      QuadFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4) →
      sArgs.stackSp = STACK_MEM_HI - 88 → sArgs.slot = c.slot →
      b.slotPtr 1 ≠ 0 → AccountView.dataPtr (b.slotPtr 1) = b.dataPtr 1 →
      sArgs.readU64 (STACK_MEM_HI - 8) = b.slotPtr 1 →
      sArgs.readU64 (STACK_MEM_HI - 48 + 0) = b.progIdPtr →
      sArgs.readU64 (STACK_MEM_HI - 48 + 8) = STACK_MEM_HI - 8 →
      sArgs.readU64 (STACK_MEM_HI - 48 + 16) = 1 →
      sArgs.readU64 (STACK_MEM_HI - 88 + 0) = AccountView.keyPtr (b.slotPtr 1) →
      sArgs.readU8 (STACK_MEM_HI - 88 + 8) = mode →
      sArgs.readU8 (STACK_MEM_HI - 88 + 9) = 1 →
      sArgs.readU64 (STACK_MEM_HI - 88 + 16) = qty →
      sArgs.readU64 (STACK_MEM_HI - 88 + 24) = (Market.readBytes m.data).markPrice →
      sArgs.readU64 (STACK_MEM_HI - 88 + 32) = STACK_MEM_HI - 48 →
      SpanValid (AccountView.keyPtr (b.slotPtr 1)) 32 →
      spansDisjoint (AccountView.keyPtr (b.slotPtr 1)) 32 (b.dataPtr 2) PflOff.size →
      spansDisjoint (AccountView.keyPtr (b.slotPtr 1)) 32 (b.dataPtr 4) PflOff.size →
      (∀ u, Below sArgs u (QuadWall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4)) →
        readPubkey u (AccountView.keyPtr (b.slotPtr 1)) = mktKey ∧
        readPubkey u (AccountView.ownerPtr (b.slotPtr 1)) = readPubkey u b.progIdPtr ∧
        u.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = Market.size) →
      Dex.read sArgs (b.dataPtr 0) = Dex.readBytes d.data →
      Market.read sArgs (b.dataPtr 1) = Market.readBytes m.data →
      PortfolioHeader.read sArgs (b.dataPtr 2) = PortfolioHeader.readBytes fL.data →
      PortfolioHeader.read sArgs (b.dataPtr 4) = PortfolioHeader.readBytes fR.data →
      (∀ j : UInt64, j.toNat < 8 →
        Leg.read sArgs (legPtrAt (b.dataPtr 2) j) = portfolioLayout.readSlotBytes fL.data j.toNat) →
      (∀ j : UInt64, j.toNat < 8 →
        Leg.read sArgs (legPtrAt (b.dataPtr 4) j) = portfolioLayout.readSlotBytes fR.data j.toNat) →
      ∃ t, Core.Kernels.tradeCore (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4)
          (STACK_MEM_HI - 88) sArgs = .ok () t ∧
        Below sArgs t (QuadWall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4)) ∧
        Dex.read t (b.dataPtr 0) = D' ∧ Market.read t (b.dataPtr 1) = M' ∧
        PortfolioHeader.read t (b.dataPtr 2) = HL' ∧ PortfolioHeader.read t (b.dataPtr 4) = HR' ∧
        Leg.read t (legPtrAt (b.dataPtr 2) 0) = LL0' ∧ Leg.read t (legPtrAt (b.dataPtr 4) 0) = LR0' ∧
        (∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read t (legPtrAt (b.dataPtr 2) j) = restLeg) ∧
        (∀ j : UInt64, j.toNat < 8 → j ≠ 0 → Leg.read t (legPtrAt (b.dataPtr 4) j) = restLeg)) :
    let metas := tradeMetas dexKey mktKey pflLKey ownerLKey pflRKey ownerRKey
    let ix := tradeIx mode qty (Market.readBytes m.data).markPrice
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c metas [ownerLKey, ownerRKey] ix pid) = .ok () t ∧
      (∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
        (matcherIxGuard : ByteArray → Prop),
        (allowedSigners ownerLKey ∧ ¬ isOffCurve ownerLKey) →
        (allowedSigners ownerRKey ∧ ¬ isOffCurve ownerRKey) →
        ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
          matcherIxGuard c (commitTx c metas [ownerLKey, ownerRKey] t) [ownerLKey, ownerRKey]) ∧
      let post := commitTx c metas [ownerLKey, ownerRKey] t
      (∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ pflLKey → k ≠ pflRKey → post.accts k = c.accts k) ∧
      ∃ d' m' fL' fR', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflLKey = some fL' ∧ post.accts pflRKey = some fR' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ fL'.owner = pid ∧ fR'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧
        fL'.data.size = fL.data.size ∧ fR'.data.size = fR.data.size ∧
        Dex.readBytes d'.data = D' ∧ Market.readBytes m'.data = M' ∧
        PortfolioHeader.readBytes fL'.data = HL' ∧ PortfolioHeader.readBytes fR'.data = HR' ∧
        portfolioLayout.readSlotBytes fL'.data 0 = LL0' ∧
        portfolioLayout.readSlotBytes fR'.data 0 = LR0' ∧
        (∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes fL'.data j = restLeg) ∧
        (∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes fR'.data j = restLeg) := by
  dsimp only
  let metas := tradeMetas dexKey mktKey pflLKey ownerLKey pflRKey ownerRKey
  let ix := tradeIx mode qty (Market.readBytes m.data).markPrice
  let b : TxSlotBundle c metas [ownerLKey, ownerRKey] ix pid 6 :=
    AgaveConstructiveStep.ofBounds bounds (by simpa [metas, tradeMetas] using! distinct)
  have nd : ∀ i : Fin 6, b.nonDup i = true := fun _ => rfl
  have a0 := slot_acct b (i := 0) hd
  have a1 := slot_acct b (i := 1) hm
  have a2 := slot_acct b (i := 2) hfL
  have a4 := slot_acct b (i := 4) hfR
  have g0 : Dex.size.toNat ≤ (b.acct 0).data.size := a0 ▸ Nat.le_of_eq size.1.symm
  have g1 : Market.size.toNat ≤ (b.acct 1).data.size := a1 ▸ Nat.le_of_eq size.2.1.symm
  have g2 : PflOff.size.toNat ≤ (b.acct 2).data.size := a2 ▸ Nat.le_of_eq size.2.2.1.symm
  have g4 : PflOff.size.toNat ≤ (b.acct 4).data.size := a4 ▸ Nat.le_of_eq size.2.2.2.symm
  have qf := trade_quadFrame b nd g0 g1 g2 g4
  obtain ⟨sArgs, hStArgs, hSpArgs, hSlotArgs, hMktArr, hFc0, hFc8, hFc16, -, -,
      hA0, hA8, hA9, hA16, hA24, hA32, hToHandler⟩ :=
    handleTrade_prefix_run b nd (fun e => by
      subst e
      exact absurd hMode (by decide)) pxCap hd hm hfL hfR owner size magic linked
  obtain ⟨hMktNz, hDataPtr, hMkSpan, hMkDisjL, hMkDisjR, hMeta⟩ :=
    trade_bundle_mkt_meta b nd hd hm hfL hfR owner.2.1 size hStArgs hSpArgs
  have preLeg (i : Fin 6) (acc : ChainAcct) (ai : b.acct i = acc)
      (gi : PflOff.size.toNat ≤ (b.acct i).data.size) (vp : SpanValid (b.dataPtr i.val) PflOff.size)
      (j : UInt64) (hj : j.toNat < 8) :
      Leg.read sArgs (legPtrAt (b.dataPtr i.val) j) = portfolioLayout.readSlotBytes acc.data j.toNat := by
    have hR := TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec (L := legLayout)
      portfolioLayout.elem b (nd i) gi (by decide) hj
    rw [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat, ai] at hR
    exact (leg_read_of_frame vp hj hStArgs).trans hR
  have hDPre : Dex.read sArgs (b.dataPtr 0) = Dex.readBytes d.data := by
    have h0 := (slotFacts b (k := 0) (by decide) (nd 0)).readStruct (svm_codec Dex) g0
    have ha0 : b.acct ⟨0, by decide⟩ = d := a0
    rw [ha0] at h0
    exact (Dex.read_eq_of_memStackOr qf.pfL.vd hStArgs (by simp)).trans h0
  have hMPre : Market.read sArgs (b.dataPtr 1) = Market.readBytes m.data := by
    have h1 := (slotFacts b (k := 1) (by decide) (nd 1)).readStruct (svm_codec Market) g1
    have ha1 : b.acct ⟨1, by decide⟩ = m := a1
    rw [ha1] at h1
    exact (Market.read_eq_of_memStackOr qf.pfL.vm hStArgs (by simp)).trans h1
  have hHLPre : PortfolioHeader.read sArgs (b.dataPtr 2) = portfolioLayout.hdr.readBytes fL.data := by
    have h2 := (slotFacts b (k := 2) (by decide) (nd 2)).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) g2)
    have ha2 : b.acct ⟨2, by decide⟩ = fL := a2
    rw [ha2] at h2
    exact (PortfolioHeader.read_eq_of_memStackOr (qf.pfL.vp.mono (by decide)) hStArgs (by simp)).trans h2
  have hHRPre : PortfolioHeader.read sArgs (b.dataPtr 4) = portfolioLayout.hdr.readBytes fR.data := by
    have h4 := (slotFacts b (k := 4) (by decide) (nd 4)).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) g4)
    have ha4 : b.acct ⟨4, by decide⟩ = fR := a4
    rw [ha4] at h4
    exact (PortfolioHeader.read_eq_of_memStackOr (qf.pfS.vp.mono (by decide)) hStArgs (by simp)).trans h4
  obtain ⟨t, hCore, hB, hDt, hMt, hHLt, hHRt, hLL0, hLR0, hLLo, hLRo⟩ :=
    hCoreStep b sArgs qf hSpArgs hSlotArgs hMktNz hDataPtr hMktArr hFc0 hFc8 hFc16
      hA0 hA8 hA9 hA16 hA24 hA32 hMkSpan hMkDisjL hMkDisjR hMeta
      hDPre hMPre hHLPre hHRPre (preLeg 2 fL a2 g2 qf.pfL.vp) (preLeg 4 fR a4 g4 qf.pfS.vp)
  have hDisp : Core.dispatch ACC_MEM_LO (serializeTx c metas [ownerLKey, ownerRKey] ix pid) = .ok () t := by
    rw [route_serialized b.hB (by simp [ix, tradeIx_size]), tradeIx_op]
    exact hToHandler t hCore
  have hDirty := trade_quad_dirty b nd g0 g1 g2 g4 hStArgs hSpArgs hB
  have hDirtyNat : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 2, 4]) := hDirty
  have wr (i : Fin 6) (hi : i.val ∈ [0, 1, 2, 4]) : metaIsWritable metas (b.key i) = true := by
    apply metaIsWritable_of_getElem metas (Nat.lt_of_lt_of_le i.isLt b.hLen)
    match i with
    | 0 | 1 | 2 | 4 => rfl
    | 3 | 5 => exact absurd hi (by decide)
  obtain ⟨d', hd', dOwn, dSz, -, dRd⟩ :=
    Dex.readBytes_commitTx b rfl hDirty (nd 0) hd (Nat.le_of_eq size.1.symm) (wr 0 (by decide))
  obtain ⟨m', hm', mOwn, mSz, -, mRd⟩ :=
    Market.readBytes_commitTx b rfl hDirty (nd 1) hm (Nat.le_of_eq size.2.1.symm) (wr 1 (by decide))
  obtain ⟨fL', hfL', lOwn, lSz, -, lRd, lLegs, -⟩ :=
    portfolioLayout.readBytes_commitTx b rfl hDirtyNat (nd 2) hfL (Nat.le_of_eq size.2.2.1.symm) (wr 2 (by decide))
  obtain ⟨fR', hfR', rOwn, rSz, -, rRd, rLegs, -⟩ :=
    portfolioLayout.readBytes_commitTx b rfl hDirtyNat (nd 4) hfR (Nat.le_of_eq size.2.2.2.symm) (wr 4 (by decide))
  have hOfLt (j : Nat) (hj : j < 8) : (UInt64.ofNat j).toNat < 8 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hj (by decide))]
    exact hj
  have hOfNe (j : Nat) (hj : j < 8) (hne : j ≠ 0) : UInt64.ofNat j ≠ 0 := fun h0 => hne (by
    have h1 := congrArg UInt64.toNat h0
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hj (by decide)), UInt64.toNat_zero] at h1)
  exact ⟨t, hDisp, fun _ _ _ _ _ hL hR => agaveStep_of_dispatch_ok b.hB hDisp (fun k hk => by
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hL
      · cases List.mem_singleton.mp hk
        exact hR),
    fun k h0 h1 h2 h4 => commitTx_not_writable_eq _ _ _ _ (by
      simp [tradeMetas, metaIsWritable, beq_false_of_ne (Ne.symm h0),
        beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2), beq_false_of_ne (Ne.symm h4)]),
    d', m', fL', fR', hd', hm', hfL', hfR',
    dOwn.trans owner.1, mOwn.trans owner.2.1, lOwn.trans owner.2.2.1, rOwn.trans owner.2.2.2,
    dSz, mSz, lSz, rSz, dRd.trans hDt, mRd.trans hMt, lRd.trans hHLt, rRd.trans hHRt,
    (lLegs 0 (by decide)).trans hLL0, (rLegs 0 (by decide)).trans hLR0,
    fun j hj hne => (lLegs j hj).trans (hLLo (UInt64.ofNat j) (hOfLt j hj) (hOfNe j hj hne)),
    fun j hj hne => (rLegs j hj).trans (hLRo (UInt64.ofNat j) (hOfLt j hj) (hOfNe j hj hne))⟩

#print axioms trade_quadFrame
#print axioms trade_quad_dirty
#print axioms trade_bundle_mkt_meta
#print axioms op11_trade_of_core

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedTradeBundleMeta."

end Percolator.Verify.TypedTradeBundleMeta
