import Percolator.Verify.TypedTradeChainHelpers
import LeanSVM.Verify.Hygiene

/-!
Forward execution of the stack-allocated `mktArr` / `freshCtx` / `TradeArgs` builder used by
Op 11 (`handleTrade`), proving exact stack-only footprint and field readback.
-/

namespace Percolator.Verify.TypedTradeStackArgs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator.Verify.AbstractWindDownAndLiveness

/-- Stack allocation and initialization of `(mktArr, freshCtx, args)` matching `handleTrade`. -/
def buildTradeArgs (p1 progIdPtr k1 : Ptr) (mode : UInt8) (qty execPrice : UInt64) :
    SolanaM Ptr := do
  let mktArr ← stackAlloc 8
  storeU64 mktArr 0 p1
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0 progIdPtr
  storeU64 freshCtx 8 mktArr
  storeU64 freshCtx 16 1
  storeU64 freshCtx 24 0
  storeU64 freshCtx 32 0
  let args ← stackAlloc 40
  storeU64 args 0 k1
  storeU64 args 8 mode.toUInt64
  storeU8 args 9 1
  storeU64 args 16 qty
  storeU64 args 24 execPrice
  storeU64 args 32 freshCtx
  return args

private theorem stackAlloc_step (s : SvmState) (n next : UInt64)
    (hAlign : ((n + 7) &&& 0xFFFFFFFFFFFFFFF8) = n)
    (hRoom : n.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNext : s.stackSp - n = next) :
    ∃ t, stackAlloc n s = .ok next t ∧ MemStackOr s t (fun _ => False) ∧
      t.stackSp = next ∧ t.slot = s.slot ∧ (∀ q, t.readU64 q = s.readU64 q) := by
  have hr : StackRoom s (((n + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat) := by
    rw [hAlign]
    exact hRoom
  have h := (fwd_stackAlloc n s hr).run
  rw [hAlign, hNext] at h
  exact ⟨{ s with stackSp := next }, h, fun _ _ => rfl, rfl, rfl, fun _ => rfl⟩

private theorem store64_step (s : SvmState) (p off v : UInt64)
    (h : (p + off).toNat + 8 ≤ STACK_MEM_HI.toNat) :
    ∃ t, storeU64 p off v s = .ok () t ∧ MemStackOr s t (fun _ => False) ∧
      t.stackSp = s.stackSp ∧ t.slot = s.slot ∧ t.readU64 (p + off) = v ∧
      t.readU8 (p + off) = v.toUInt8 ∧
      (∀ q, q.toNat + 8 ≤ 2 ^ 64 →
        ((p + off).toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ (p + off).toNat) →
        t.readU64 q = s.readU64 q) ∧
      (∀ x, (x.toNat < (p + off).toNat ∨ (p + off).toNat + 8 ≤ x.toNat) →
        t.readU8 x = s.readU8 x) := by
  have hFit : (p + off).toNat + 8 ≤ 2 ^ 64 := Nat.le_trans h (by decide)
  have hFit4 : ((p + off) + 4).toNat + 4 ≤ 2 ^ 64 := by
    have h4 : (4 : UInt64).toNat = 4 := rfl
    rw [u64_add_toNat_noWrap (by omega), h4]
    omega
  have hFit2 : ((p + off) + 2).toNat + 2 ≤ 2 ^ 64 := by
    have h2 : (2 : UInt64).toNat = 2 := rfl
    rw [u64_add_toNat_noWrap (by omega), h2]
    omega
  refine ⟨s.writeU64 (p + off) v, rfl, CpiBufAuto.stackOnly_writeU64 v h, rfl, rfl,
    SvmState.readU64_writeU64_same s (p + off) v, ?_,
    fun q hq hd => readU64_writeU64_disjoint_span s (p + off) q v hFit hq hd,
    fun x hx => mem_writeU64_outside_span s (p + off) x v hFit fun hs => by
      unfold inSpan at hs
      have h8 : (8 : UInt64).toNat = 8 := rfl
      omega⟩
  change (s.writeU64 (p + off) v).mem (p + off) = v.toUInt8
  unfold SvmState.writeU64
  rw [mem_writeU32_outside _ _ _ _ hFit4 fun hs => by
    unfold inSpan at hs
    have h4 : (4 : UInt64).toNat = 4 := rfl
    rw [u64_add_toNat_noWrap (by omega), h4] at hs
    omega]
  unfold SvmState.writeU32
  rw [mem_writeU16_outside _ _ _ _ hFit2 fun hs => by
    unfold inSpan at hs
    have h2 : (2 : UInt64).toNat = 2 := rfl
    rw [u64_add_toNat_noWrap (by omega), h2] at hs
    omega]
  unfold SvmState.writeU16 SvmState.writeU8
  have hNe1 : (p + off == p + off + 1) = false := by
    apply beq_false_of_ne
    intro eq
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have heq := congrArg UInt64.toNat eq
    rw [u64_add_toNat_noWrap (a := p + off) (b := 1) (by omega), h1] at heq
    omega
  simp only [hNe1, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
  exact UInt8.toNat_inj.mp (by simp)

private theorem store8_step (s : SvmState) (p off : UInt64) (v : UInt8)
    (h : (p + off).toNat + 1 ≤ STACK_MEM_HI.toNat) :
    ∃ t, storeU8 p off v s = .ok () t ∧ MemStackOr s t (fun _ => False) ∧
      t.stackSp = s.stackSp ∧ t.slot = s.slot ∧ t.readU8 (p + off) = v ∧
      (∀ q, q.toNat + 8 ≤ 2 ^ 64 →
        ((p + off).toNat + 1 ≤ q.toNat ∨ q.toNat + 8 ≤ (p + off).toNat) →
        t.readU64 q = s.readU64 q) ∧
      (∀ x, x ≠ p + off → t.readU8 x = s.readU8 x) := by
  refine ⟨s.writeU8 (p + off) v, rfl, CpiBufAuto.stackOnly_writeU8 v h, rfl, rfl,
    readU8_writeU8_same s (p + off) v, ?_, fun x hx => by
      change (s.writeU8 (p + off) v).mem x = s.mem x
      simp [SvmState.writeU8, hx]⟩
  intro q hq hd
  exact readU64_eq_of_memEqRange hq fun x hx => by
    unfold inSpan at hx
    have hNe : x ≠ p + off := fun eq => by
      have hEq := congrArg UInt64.toNat eq
      have h8 : (8 : UInt64).toNat = 8 := rfl
      omega
    simp [SvmState.writeU8, hNe]

/-- Forward execution of `buildTradeArgs` from `s0.stackSp = STACK_MEM_HI`: preserves all
non-stack memory, advances `stackSp` to `STACK_MEM_HI - 88`, and proves every field readback. -/
theorem stack_args_build (s0 : SvmState) (hSp0 : s0.stackSp = STACK_MEM_HI)
    (p1 progIdPtr k1 : Ptr) (mode : UInt8) (qty execPrice : UInt64) :
    let mktArr : Ptr := STACK_MEM_HI - 8
    let freshCtx : Ptr := STACK_MEM_HI - 48
    let args : Ptr := STACK_MEM_HI - 88
    ∃ sArgs,
      buildTradeArgs p1 progIdPtr k1 mode qty execPrice s0 = .ok args sArgs ∧
      MemStackOr s0 sArgs (fun _ => False) ∧
      sArgs.stackSp = args ∧ sArgs.slot = s0.slot ∧
      sArgs.readU64 mktArr = p1 ∧
      sArgs.readU64 (freshCtx + 0) = progIdPtr ∧ sArgs.readU64 (freshCtx + 8) = mktArr ∧
      sArgs.readU64 (freshCtx + 16) = 1 ∧ sArgs.readU64 (freshCtx + 24) = 0 ∧
      sArgs.readU64 (freshCtx + 32) = 0 ∧ sArgs.readU64 (args + 0) = k1 ∧
      sArgs.readU8 (args + 8) = mode ∧ sArgs.readU8 (args + 9) = 1 ∧
      sArgs.readU64 (args + 16) = qty ∧ sArgs.readU64 (args + 24) = execPrice ∧
      sArgs.readU64 (args + 32) = freshCtx := by
  dsimp only
  let mktArr : Ptr := STACK_MEM_HI - 8
  let freshCtx : Ptr := STACK_MEM_HI - 48
  let args : Ptr := STACK_MEM_HI - 88
  have hAl8 : ((8 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 8 := by decide
  have hAl40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  have hRm1 : (8 : UInt64).toNat ≤ s0.stackSp.toNat ∧ s0.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hSp0]
    exact ⟨by decide, by decide⟩
  obtain ⟨a1, hA1, hmA1, hspA1, hslA1, -⟩ :=
    stackAlloc_step s0 8 mktArr hAl8 hRm1 (hSp0 ▸ rfl)
  obtain ⟨u0, hsu0, hm0, hsp0, hsl0, hrMkt0, -, -, -⟩ := store64_step a1 mktArr 0 p1 (by decide)
  have hspU0 : u0.stackSp = mktArr := hsp0.trans hspA1
  obtain ⟨a2, hA2, hmA2, hspA2, hslA2, hqA2⟩ :=
    stackAlloc_step u0 40 freshCtx hAl40 ⟨hspU0 ▸ by decide, hspU0 ▸ by decide⟩ (hspU0 ▸ by decide)
  obtain ⟨v0, hsv0, hmv0, hspv0, hslv0, hrv0, -, hqv0, -⟩ := store64_step a2 freshCtx 0 progIdPtr (by decide)
  obtain ⟨v1, hsv1, hmv1, hspv1, hslv1, hrv1, -, hqv1, -⟩ := store64_step v0 freshCtx 8 mktArr (by decide)
  obtain ⟨v2, hsv2, hmv2, hspv2, hslv2, hrv2, -, hqv2, -⟩ := store64_step v1 freshCtx 16 1 (by decide)
  obtain ⟨v3, hsv3, hmv3, hspv3, hslv3, hrv3, -, hqv3, -⟩ := store64_step v2 freshCtx 24 0 (by decide)
  obtain ⟨u1, hsu1, hmu1, hsp1, hsl1, hru1, -, hqu1, -⟩ := store64_step v3 freshCtx 32 0 (by decide)
  have hspU1 : u1.stackSp = freshCtx := hsp1.trans (hspv3.trans (hspv2.trans (hspv1.trans (hspv0.trans hspA2))))
  obtain ⟨a3, hA3, hmA3, hspA3, hslA3, hqA3⟩ :=
    stackAlloc_step u1 40 args hAl40 ⟨hspU1 ▸ by decide, hspU1 ▸ by decide⟩ (hspU1 ▸ by decide)
  obtain ⟨w0, hsw0, hmw0, hspw0, hslw0, hrw0, -, hqw0, -⟩ := store64_step a3 args 0 k1 (by decide)
  obtain ⟨w1, hsw1, hmw1, hspw1, hslw1, -, hrw1b, hqw1, -⟩ := store64_step w0 args 8 mode.toUInt64 (by decide)
  obtain ⟨w2, hsw2, hmw2, hspw2, hslw2, hrw2b, hqw2, hxw2⟩ := store8_step w1 args 9 1 (by decide)
  obtain ⟨w3, hsw3, hmw3, hspw3, hslw3, hrw3, -, hqw3, hxw3⟩ := store64_step w2 args 16 qty (by decide)
  obtain ⟨w4, hsw4, hmw4, hspw4, hslw4, hrw4, -, hqw4, hxw4⟩ := store64_step w3 args 24 execPrice (by decide)
  obtain ⟨sArgs, hs5, hm5, hsp5, hsl5, hr5, -, hq5, hx5⟩ := store64_step w4 args 32 freshCtx (by decide)
  have hTail (p : UInt64) (hHi : (args + 40).toNat ≤ p.toNat ∧ p.toNat + 8 ≤ 2 ^ 64) :
      sArgs.readU64 p = u1.readU64 p := by
    have hLe (n : Nat) (hn : n ≤ (args + 40).toNat) : n ≤ p.toNat := Nat.le_trans hn hHi.1
    rw [hq5 p hHi.2 (Or.inl (hLe _ (by decide))), hqw4 p hHi.2 (Or.inl (hLe _ (by decide))),
      hqw3 p hHi.2 (Or.inl (hLe _ (by decide))), hqw2 p hHi.2 (Or.inl (hLe _ (by decide))),
      hqw1 p hHi.2 (Or.inl (hLe _ (by decide))), hqw0 p hHi.2 (Or.inl (hLe _ (by decide))), hqA3 p]
  have hBuild : buildTradeArgs p1 progIdPtr k1 mode qty execPrice s0 = .ok args sArgs := by
    unfold buildTradeArgs
    refine bind_step hA1 (bind_step hsu0 (bind_step hA2 (bind_step hsv0 (bind_step hsv1 ?_))))
    refine bind_step hsv2 (bind_step hsv3 (bind_step hsu1 (bind_step hA3 (bind_step hsw0 ?_))))
    exact bind_step hsw1 (bind_step hsw2 (bind_step hsw3 (bind_step hsw4 (bind_step hs5 rfl))))
  have hStack : MemStackOr s0 sArgs (fun _ => False) :=
    (((((hmA1.trans_same hm0).trans_same hmA2).trans_same
      ((((hmv0.trans_same hmv1).trans_same hmv2).trans_same hmv3).trans_same hmu1)).trans_same hmA3).trans_same
      (((((hmw0.trans_same hmw1).trans_same hmw2).trans_same hmw3).trans_same hmw4).trans_same hm5))
  have hSpFinal : sArgs.stackSp = args :=
    hsp5.trans (hspw4.trans (hspw3.trans (hspw2.trans (hspw1.trans (hspw0.trans hspA3)))))
  have hSlotFinal : sArgs.slot = s0.slot :=
    hsl5.trans (hslw4.trans (hslw3.trans (hslw2.trans (hslw1.trans (hslw0.trans (hslA3.trans
      (hsl1.trans (hslv3.trans (hslv2.trans (hslv1.trans (hslv0.trans (hslA2.trans (hsl0.trans hslA1)))))))))))))
  have hModeByte : mode.toUInt64.toUInt8 = mode := UInt8.toNat_inj.mp (by simp)
  refine ⟨sArgs, hBuild, hStack, hSpFinal, hSlotFinal, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr5⟩
  · rw [hTail _ ⟨by decide, by decide⟩, hqu1 _ (by decide) (by decide), hqv3 _ (by decide) (by decide),
      hqv2 _ (by decide) (by decide), hqv1 _ (by decide) (by decide), hqv0 _ (by decide) (by decide),
      hqA2, ← u64_add_0 (STACK_MEM_HI - 8)]
    exact hrMkt0
  · rw [hTail _ ⟨by decide, by decide⟩, hqu1 _ (by decide) (by decide), hqv3 _ (by decide) (by decide),
      hqv2 _ (by decide) (by decide), hqv1 _ (by decide) (by decide)]
    exact hrv0
  · rw [hTail _ ⟨by decide, by decide⟩, hqu1 _ (by decide) (by decide), hqv3 _ (by decide) (by decide),
      hqv2 _ (by decide) (by decide)]
    exact hrv1
  · rw [hTail _ ⟨by decide, by decide⟩, hqu1 _ (by decide) (by decide), hqv3 _ (by decide) (by decide)]
    exact hrv2
  · rw [hTail _ ⟨by decide, by decide⟩, hqu1 _ (by decide) (by decide)]
    exact hrv3
  · rw [hTail _ ⟨by decide, by decide⟩]
    exact hru1
  · rw [hq5 _ (by decide) (by decide), hqw4 _ (by decide) (by decide), hqw3 _ (by decide) (by decide),
      hqw2 _ (by decide) (by decide), hqw1 _ (by decide) (by decide)]
    exact hrw0
  · rw [hx5 _ (by decide), hxw4 _ (by decide), hxw3 _ (by decide), hxw2 _ (by decide), hrw1b]
    exact hModeByte
  · rw [hx5 _ (by decide), hxw4 _ (by decide), hxw3 _ (by decide)]
    exact hrw2b
  · rw [hq5 _ (by decide) (by decide), hqw4 _ (by decide) (by decide)]
    exact hrw3
  · rw [hq5 _ (by decide) (by decide)]
    exact hrw4

theorem buildTradeArgs_bind (s0 : SvmState) (p1 progIdPtr k1 : Ptr)
    (mode : UInt8) (qty execPrice : UInt64) (a : Ptr) (sArgs : SvmState)
    (hBuild : buildTradeArgs p1 progIdPtr k1 mode qty execPrice s0 = .ok a sArgs)
    (k : Ptr → SolanaM Unit) :
    (do
      let mktArr ← stackAlloc 8
      storeU64 mktArr 0 p1
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 progIdPtr
      storeU64 freshCtx 8 mktArr
      storeU64 freshCtx 16 1
      storeU64 freshCtx 24 0
      storeU64 freshCtx 32 0
      let args ← stackAlloc 40
      storeU64 args 0 k1
      storeU64 args 8 mode.toUInt64
      storeU8 args 9 1
      storeU64 args 16 qty
      storeU64 args 24 execPrice
      storeU64 args 32 freshCtx
      k args) s0 = k a sArgs := by
  have hc : (do
      let mktArr ← stackAlloc 8
      storeU64 mktArr 0 p1
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 progIdPtr
      storeU64 freshCtx 8 mktArr
      storeU64 freshCtx 16 1
      storeU64 freshCtx 24 0
      storeU64 freshCtx 32 0
      let args ← stackAlloc 40
      storeU64 args 0 k1
      storeU64 args 8 mode.toUInt64
      storeU8 args 9 1
      storeU64 args 16 qty
      storeU64 args 24 execPrice
      storeU64 args 32 freshCtx
      k args) = (buildTradeArgs p1 progIdPtr k1 mode qty execPrice >>= k) := by
    unfold buildTradeArgs
    simp only [bind_assoc, pure_bind]
  rw [hc]
  simp only [Bind.bind, SolanaM.bind, hBuild]

#print axioms stack_args_build
#print axioms buildTradeArgs_bind

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedTradeStackArgs."

end Percolator.Verify.TypedTradeStackArgs
