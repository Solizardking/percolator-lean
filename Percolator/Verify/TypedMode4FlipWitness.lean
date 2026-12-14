import Percolator.Verify.TypedMode4BothIm

/-!
Concrete kernel-verified witness for Issue #159 (`tradeNettedCore` mode-4 flip to a smaller
opposite leg where the rich counterparty passes IM while the under-IM flipper fails):
- Market: `markPrice = 1_000_000`, `imBps = 1000` (10%), `mmBps = 500` (5%), `tradeFeeBps = 0`.
- Alice (`fSeller`): Long 4 (`rawBasis = 4_000_000`), `capital = 50_000`, `lockedMm = 200_000`,
  total equity `250_000 < IM 400_000` (under-IM on her long 4).
- Bob (`fBuyer`): Short 4 (`rawBasis = 4_000_000`), `capital = 10_000_000`, `lockedMm = 200_000` (rich).
- `q = 7_000_000` (close 4 + flip Alice to Short 3 needing `300_000 IM > 250_000`):
  compiled `tradeNettedCore` returns `.err PErr.insufficientMargin` (`107`)!
- `q = 6_000_000` (close 4 + flip Alice to Short 2 needing `200_000 IM ≤ 250_000`):
  compiled `tradeNettedCore` succeeds with BOTH Bob AND Alice satisfying `PortImOk`!
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedMode4FlipWitness

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels
open Percolator.Verify.TypedTradeWire3

def wDex    : Ptr := ACC_MEM_LO + 0x1000
def wMktKey : Ptr := ACC_MEM_LO + 0x2000
def wMkt    : Ptr := ACC_MEM_LO + 0x2100
def wBob    : Ptr := ACC_MEM_LO + 0x3000
def wAlice  : Ptr := ACC_MEM_LO + 0x4000
def wArgs   : Ptr := ACC_MEM_LO + 0x5000
def wSlot   : UInt64 := 10

private def byteOfWord (w : UInt64) (lane : UInt64) : UInt8 :=
  (w >>> (lane <<< 3)).toUInt8

private def mktWord (wOff : UInt64) : UInt64 :=
  if wOff == 0 then MAGIC_MARKET.toUInt64 ||| (STATUS_ACTIVE.toUInt64 <<< 32)
  else if wOff == 8 then 1
  else if wOff == 80 then 1000000
  else if wOff == 88 then wSlot
  else if wOff == 112 then 10
  else if wOff == 128 then 1000
  else if wOff == 136 then 500
  else if wOff == 168 then 100000000
  else if wOff == 208 then 4000000
  else if wOff == 216 then 4000000
  else if wOff == 224 then 4000000
  else if wOff == 232 then 4000000
  else if wOff == 240 then ADL_ONE
  else if wOff == 248 then ADL_ONE
  else if wOff == 256 then K_ZERO
  else if wOff == 264 then K_ZERO
  else if wOff == 288 then 2
  else if wOff == 296 then 1
  else 0

private def pflWord (cap : UInt64) (side : UInt8) (wOff : UInt64) : UInt64 :=
  if wOff == 0 then MAGIC_PORTFOLIO.toUInt64
  else if wOff == 16 then 200000
  else if wOff == 88 then cap
  else if wOff == 96 then 200000
  else if wOff == 104 then 400000
  else if wOff == 144 then (1 : UInt64) ||| (side.toUInt64 <<< 8)
  else if wOff == 152 then 1
  else if wOff == 192 then 4000000
  else if wOff == 200 then K_ZERO
  else if wOff == 216 then 200000
  else if wOff == 224 then 400000
  else if wOff == 232 then wSlot
  else if wOff == 240 then 200000
  else 0

private def argsWord (qty : UInt64) (wOff : UInt64) : UInt64 :=
  if wOff == 0 then wMktKey
  else if wOff == 8 then (4 : UInt64) ||| ((1 : UInt64) <<< 8)
  else if wOff == 16 then qty
  else 0

private def flipMem (qty : UInt64) (a : Ptr) : UInt8 :=
  if wMkt ≤ a && a < wMkt + Market.size then
    let off := a - wMkt
    byteOfWord (mktWord (off &&& 0xFFFFFFFFFFFFFFF8)) (off &&& 7)
  else if wBob ≤ a && a < wBob + PflOff.size then
    let off := a - wBob
    byteOfWord (pflWord 10000000 SIDE_SHORT (off &&& 0xFFFFFFFFFFFFFFF8)) (off &&& 7)
  else if wAlice ≤ a && a < wAlice + PflOff.size then
    let off := a - wAlice
    byteOfWord (pflWord 50000 SIDE_LONG (off &&& 0xFFFFFFFFFFFFFFF8)) (off &&& 7)
  else if wArgs ≤ a && a < wArgs + TradeArgs.size then
    let off := a - wArgs
    byteOfWord (argsWord qty (off &&& 0xFFFFFFFFFFFFFFF8)) (off &&& 7)
  else 0

/-- Concrete pre-state for Alice (Long 4, equity 250k < IM 400k) vs rich Bob (Short 4),
    with Bob buying `qty` from Alice under mode 4 (`tradeNettedCore`). -/
def flipState (qty : UInt64) : SvmState :=
  { SvmState.empty with slot := wSlot, stackSp := STACK_MEM_HI, mem := flipMem qty }

private def legImOkBool (s : SvmState) (p slot : Ptr) (j : Nat) : Bool :=
  let L := Leg.read s (legPtrAt p (UInt64.ofNat j))
  if L.active != 0 && L.side != SIDE_FLAT then
    L.lastRefreshSlot == slot && L.bankruptMark == 0 && decide (L.cachedMm ≤ L.lockedMm)
  else true

private def portImOkBool (s : SvmState) (p slot : Ptr) : Bool :=
  let H := PortfolioHeader.read s p
  decide (H.totalIm.toNat ≤ H.capital.toNat + H.totalLockedMm.toNat) &&
    (List.range 8).all (legImOkBool s p slot)

private theorem portImOk_of_bool {s : SvmState} {p slot : Ptr}
    (h : portImOkBool s p slot = true) : PortImOk s p slot := by
  unfold portImOkBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun j hj hAct hSide => ?_⟩
  have hJ := h.2 j.toNat hj
  unfold legImOkBool at hJ
  have hOf : UInt64.ofNat j.toNat = j := UInt64.ofNat_toNat
  rw [hOf] at hJ
  have hCond : ((Leg.read s (legPtrAt p j)).active != 0 &&
      (Leg.read s (legPtrAt p j)).side != SIDE_FLAT) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne]
    exact ⟨hAct, hSide⟩
  rw [ite_eq_left hCond] at hJ
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hJ
  exact ⟨hJ.1.1, hJ.1.2, hJ.2⟩

private def checkErrCode (r : SvmStep Unit) (code : UInt64) : Bool :=
  match r with
  | .err c _ => c == code
  | .ok _ _ => false

private def checkFlip6Post (t : SvmState) : Bool :=
  portImOkBool t wBob wSlot &&
  portImOkBool t wAlice wSlot &&
  ((Leg.read t (legPtrAt wAlice 0)).active == 1) &&
  ((Leg.read t (legPtrAt wAlice 0)).side == SIDE_SHORT) &&
  ((Leg.read t (legPtrAt wAlice 0)).rawBasis == 2000000) &&
  ((PortfolioHeader.read t wAlice).totalIm == 200000) &&
  ((PortfolioHeader.read t wAlice).capital + (PortfolioHeader.read t wAlice).totalLockedMm == 250000) &&
  ((Leg.read t (legPtrAt wBob 0)).active == 1) &&
  ((Leg.read t (legPtrAt wBob 0)).side == SIDE_LONG) &&
  ((Leg.read t (legPtrAt wBob 0)).rawBasis == 2000000)

private def checkOkFlip6 (r : SvmStep Unit) : Bool :=
  match r with
  | .ok () t => checkFlip6Post t
  | .err _ _ => false

private theorem flip7_err_bool :
    checkErrCode (tradeNettedCore wDex wMkt wBob wAlice wArgs (flipState 7000000))
      PErr.insufficientMargin = true := by
  decide +kernel

private theorem flip6_ok_bool :
    checkOkFlip6 (tradeNettedCore wDex wMkt wBob wAlice wArgs (flipState 6000000)) = true := by
  decide +kernel

/-- Concrete pre-state facts: Alice starts Long 4 with equity `250_000 < IM 400_000`
    while Bob starts Short 4 with equity `10_200_000`. -/
theorem witness_pre_facts :
    (Leg.read (flipState 7000000) (legPtrAt wAlice 0)).side = SIDE_LONG ∧
    (Leg.read (flipState 7000000) (legPtrAt wAlice 0)).rawBasis = 4000000 ∧
    (PortfolioHeader.read (flipState 7000000) wAlice).capital +
      (PortfolioHeader.read (flipState 7000000) wAlice).totalLockedMm = 250000 ∧
    (PortfolioHeader.read (flipState 7000000) wAlice).totalIm = 400000 ∧
    (Leg.read (flipState 7000000) (legPtrAt wBob 0)).side = SIDE_SHORT ∧
    (Leg.read (flipState 7000000) (legPtrAt wBob 0)).rawBasis = 4000000 := by
  decide +kernel

/-- **Kernel-verified rejection witness (`q = 7_000_000`, Issue #159)**:
    Alice flips from Long 4 (equity 250k) to Short 3 (needing 300k IM > 250k) against rich Bob,
    compiled `tradeNettedCore` rejects with `PErr.insufficientMargin` (`107`). -/
theorem witness_flip_q7_rejects_im :
    ∃ sErr : SvmState,
      tradeNettedCore wDex wMkt wBob wAlice wArgs (flipState 7000000) =
        .err PErr.insufficientMargin sErr := by
  have h := flip7_err_bool
  unfold checkErrCode at h
  cases hRun : tradeNettedCore wDex wMkt wBob wAlice wArgs (flipState 7000000) with
  | ok _ _ =>
    rw [hRun] at h
    exact Bool.noConfusion h
  | err c sErr =>
    rw [hRun] at h
    exact ⟨sErr, by rw [beq_iff_eq.mp h]⟩

/-- **Kernel-verified acceptance witness (`q = 6_000_000`, Issue #159)**:
    Alice flips from Long 4 (equity 250k) to Short 2 (needing 200k IM ≤ 250k) against rich Bob,
    compiled `tradeNettedCore` succeeds with BOTH Bob AND Alice satisfying `PortImOk`! -/
theorem witness_flip_q6_accepts_bothIm :
    ∃ sPost : SvmState,
      tradeNettedCore wDex wMkt wBob wAlice wArgs (flipState 6000000) = .ok () sPost ∧
      PortImOk sPost wBob (flipState 6000000).slot ∧
      PortImOk sPost wAlice (flipState 6000000).slot ∧
      (Leg.read sPost (legPtrAt wAlice 0)).active = 1 ∧
      (Leg.read sPost (legPtrAt wAlice 0)).side = SIDE_SHORT ∧
      (Leg.read sPost (legPtrAt wAlice 0)).rawBasis = 2000000 ∧
      (PortfolioHeader.read sPost wAlice).totalIm = 200000 ∧
      (PortfolioHeader.read sPost wAlice).capital +
        (PortfolioHeader.read sPost wAlice).totalLockedMm = 250000 ∧
      (Leg.read sPost (legPtrAt wBob 0)).active = 1 ∧
      (Leg.read sPost (legPtrAt wBob 0)).side = SIDE_LONG ∧
      (Leg.read sPost (legPtrAt wBob 0)).rawBasis = 2000000 := by
  have h := flip6_ok_bool
  unfold checkOkFlip6 at h
  cases hRun : tradeNettedCore wDex wMkt wBob wAlice wArgs (flipState 6000000) with
  | err _ _ =>
    rw [hRun] at h
    exact Bool.noConfusion h
  | ok u sPost =>
    cases u
    rw [hRun] at h
    unfold checkFlip6Post at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨sPost, rfl, portImOk_of_bool h.1.1.1.1.1.1.1.1.1, portImOk_of_bool h.1.1.1.1.1.1.1.1.2,
      h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2,
      h.1.1.2, h.1.2, h.2⟩

end Percolator.Verify.TypedMode4FlipWitness

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMode4FlipWitness."
