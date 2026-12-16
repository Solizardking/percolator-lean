import Percolator.Verify.AbstractExactVaultSpecAdminInitFill

/-! # Exact Vault Spec, Admin Group: Init Record (Issue #171)

`init_fill_exact`: the compiled fill kernel `initFill` of Op 0 leaves the vault record equal to
the pure model `initVault` of its arguments, the five source keys and the eight instruction market
words, all read in the state BEFORE the fill, and changes no byte outside the vault span.

Premises are layout only: the vault span is valid account memory, and the five key sources and
the 64 bytes of instruction market slots lie apart from it. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactVaultSpecAdminInitRecord
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep
open LeanSVM.AccountView (dataPtr keyPtr)
open Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractExactVaultSpecModel Percolator.Verify.AbstractExactVaultSpecAdminInitFill
open Percolator.Verify.AbstractSameSlotPoolVaultInitSplit (initFill)

theorem init_fill_exact {vault dex pfl fee core matcher : AccountView} {bump count : UInt8}
    {lockup cap minimum delay : UInt64} {markets : Ptr} {s t : SvmState}
    (valid : SpanValid (dataPtr vault) PvOff.size) (bound : count.toUInt64 ≤ MAX_LEGS)
    (keys : ∀ k ∈ [keyPtr core, keyPtr dex, keyPtr pfl, keyPtr fee, keyPtr matcher],
      k.toNat + 32 ≤ 2 ^ 64 ∧ spansDisjoint (dataPtr vault) PvOff.size k 32)
    (words : markets.toNat + 64 ≤ 2 ^ 64 ∧ spansDisjoint (dataPtr vault) PvOff.size markets 64)
    (run : initFill vault dex pfl fee core matcher bump count lockup cap minimum delay markets s = .ok () t) :
    VaultRec.read t (dataPtr vault) = initVault bump count (readPubkey s (keyPtr core))
        (readPubkey s (keyPtr dex)) (readPubkey s (keyPtr pfl)) (readPubkey s (keyPtr fee))
        (readPubkey s (keyPtr matcher)) lockup cap minimum delay (ixWords s markets) ∧
      ∀ x, ¬ inSpan (dataPtr vault) PvOff.size x → t.mem x = s.mem x := by
  unfold initFill at run
  svm_symexec run
  obtain ⟨zero, zout, _⟩ := zeroWords_span valid (by decide) hzero
  have F2 : Fill s₁ s₂ (dataPtr vault) [(PvOff.magic.toNat, 4)] := hs₂ ▸ Fill.u32 valid (by decide)
  have F3 : Fill s₂ s₃ (dataPtr vault) [(PvOff.pdaBump.toNat, 1)] := hs₃ ▸ Fill.u8 valid (by decide)
  have F4 : Fill s₃ s₄ (dataPtr vault) [(PvOff.allowedCount.toNat, 1)] := hs₄ ▸ Fill.u8 valid (by decide)
  obtain ⟨F5, k5⟩ := Fill.key valid (by decide) (keys _ (by simp)) hcopy
  obtain ⟨F6, k6⟩ := Fill.key valid (by decide) (keys _ (by simp)) hcopy_1
  obtain ⟨F7, k7⟩ := Fill.key valid (by decide) (keys _ (by simp)) hcopy_2
  obtain ⟨F8, k8⟩ := Fill.key valid (by decide) (keys _ (by simp)) hcopy_3
  obtain ⟨F9, k9⟩ := Fill.key valid (by decide) (keys _ (by simp)) hcopy_4
  have F10 : Fill s₉ s₁₀ (dataPtr vault) [(PvOff.lockupSlots.toNat, 8)] := hs₁₀ ▸ Fill.u64 valid (by decide)
  have F11 : Fill s₁₀ s₁₁ (dataPtr vault) [(PvOff.depositCap.toNat, 8)] := hs₁₁ ▸ Fill.u64 valid (by decide)
  have F12 : Fill s₁₁ s₁₂ (dataPtr vault) [(PvOff.minDeposit.toNat, 8)] := hs₁₂ ▸ Fill.u64 valid (by decide)
  have F13 : Fill s₁₂ s₁₃ (dataPtr vault) [(PvOff.withdrawDelaySlots.toNat, 8)] :=
    hs₁₃ ▸ Fill.u64 valid (by decide)
  have slots := valid.subspan (off := PvOff.allowedMarkets) (subSz := 64) (by decide)
  have slotsNat := (valid.field_noWrap (off := PvOff.allowedMarkets) (w := 64) (by decide)).1
  obtain ⟨lout, lvals⟩ := markets_copy 0 bound slots words.1 (by
    have far := words.2
    unfold spansDisjoint at far ⊢
    change _ + 304 ≤ _ ∨ _ at far
    change (dataPtr vault + PvOff.allowedMarkets).toNat + 64 ≤ _ ∨ _
    change _ = _ + 200 at slotsNat
    omega) _ _ run
  have FL : Fill s₁₃ t (dataPtr vault) [(PvOff.allowedMarkets.toNat, 64)] :=
    Fill.of_local (w := 64) valid (by decide) lout
  have P4 := (F2.trans F3).trans F4
  have P5 := P4.trans F5
  have P6 := P5.trans F6
  have P7 := P6.trans F7
  have P8 := P7.trans F8
  have P13 := ((((P8.trans F9).trans F10).trans F11).trans F12).trans F13
  have T12 := F13.kept.trans FL.kept
  have T11 := F12.kept.trans T12
  have T10 := F11.kept.trans T11
  have T9 := F10.kept.trans T10
  have T8 := F9.kept.trans T9
  have T7 := F8.kept.trans T8
  have T6 := F7.kept.trans T7
  have T5 := F6.kept.trans T6
  have T4 := F5.kept.trans T5
  have T3 := F4.kept.trans T4
  have T2 := F3.kept.trans T3
  have T1 := F2.kept.trans T2
  have pre {u : SvmState} {d : List (Nat × Nat)} (P : Fill s₁ u (dataPtr vault) d) :
      ∀ x, ¬ inSpan (dataPtr vault) PvOff.size x → u.mem x = s.mem x :=
    fun x hx => (P.out x hx).trans (zout x hx)
  have eMagic : t.readU32 (dataPtr vault + PvOff.magic) = MAGIC_PVAULT := by
    rw [T2.readU32 (off := PvOff.magic) (by decide) (by decide), hs₂]
    exact readU32_writeU32_same _ _ _
  have eBump : t.readU8 (dataPtr vault + PvOff.pdaBump) = bump := by
    rw [T3.readU8 (off := PvOff.pdaBump) (by decide) (by decide), hs₃]
    exact readU8_writeU8_same _ _ _
  have eCount : t.readU8 (dataPtr vault + PvOff.allowedCount) = count := by
    rw [T4.readU8 (off := PvOff.allowedCount) (by decide) (by decide), hs₄]
    exact readU8_writeU8_same _ _ _
  have ePerc := (T5.readKey (off := PvOff.percProg) (by decide) (by decide)).trans
    (k5.trans (srcKey (pre P4) (keys _ (by simp))))
  have eDex := (T6.readKey (off := PvOff.dex) (by decide) (by decide)).trans
    (k6.trans (srcKey (pre P5) (keys _ (by simp))))
  have ePfl := (T7.readKey (off := PvOff.vaultPortfolio) (by decide) (by decide)).trans
    (k7.trans (srcKey (pre P6) (keys _ (by simp))))
  have eFee := (T8.readKey (off := PvOff.vaultFeeTok) (by decide) (by decide)).trans
    (k8.trans (srcKey (pre P7) (keys _ (by simp))))
  have eMatcher := (T9.readKey (off := PvOff.allowedMatcherProg) (by decide) (by decide)).trans
    (k9.trans (srcKey (pre P8) (keys _ (by simp))))
  have eLock : t.readU64 (dataPtr vault + PvOff.lockupSlots) = lockup := by
    rw [T10.readU64 (off := PvOff.lockupSlots) (by decide) (by decide), hs₁₀]
    exact readU64_writeU64_same' _ _ _
  have eCap : t.readU64 (dataPtr vault + PvOff.depositCap) = cap := by
    rw [T11.readU64 (off := PvOff.depositCap) (by decide) (by decide), hs₁₁]
    exact readU64_writeU64_same' _ _ _
  have eMin : t.readU64 (dataPtr vault + PvOff.minDeposit) = minimum := by
    rw [T12.readU64 (off := PvOff.minDeposit) (by decide) (by decide), hs₁₂]
    exact readU64_writeU64_same' _ _ _
  have eDelay : t.readU64 (dataPtr vault + PvOff.withdrawDelaySlots) = delay := by
    rw [FL.kept.readU64 (off := PvOff.withdrawDelaySlots) (by decide) (by decide), hs₁₃]
    exact readU64_writeU64_same' _ _ _
  have eZero (off : Ptr) (fit : off.toNat + 8 ≤ PvOff.size.toNat)
      (cl : clear _ off.toNat 8 = true) : t.readU64 (dataPtr vault + off) = 0 :=
    (T1.readU64 fit cl).trans (readU64_zero_of_span valid fit zero)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have hz13 : ∀ x, inSpan (dataPtr vault + PvOff.allowedMarkets) 64 x → s₁₃.mem x = 0 := fun x hx =>
    (P13.kept.memEq (off := PvOff.allowedMarkets) (w := 64) (by decide) (by decide) x hx).trans
      (zero x (valid.inSpan_sub (by decide) hx))
  have slot (j : Nat) (hj : j < 8) (k o : Ptr) (hk : k = UInt64.ofNat j * 8)
      (ho : o = PvOff.allowedMarkets + k) : t.readU64 (dataPtr vault + o) =
        if j < count.toUInt64.toNat then s.readU64 (markets + k) else 0 := by
    have kNat : k.toNat = j * 8 := hk ▸ word_off hj
    have mk : (markets + k).toNat = markets.toNat + j * 8 := by
      rw [u64_add_toNat_noWrap (by omega), kNat]
    rw [ho, ← u64_add_assoc, lvals j hj k hk]
    by_cases c : j < count.toUInt64.toNat
    · rw [ite_eq_left ⟨Nat.zero_le _, c⟩, ite_eq_left c]
      exact readU64_eq_of_memEqRange (by omega) fun x hx => pre P13 x fun hin => by
        have far := words.2
        unfold inSpan at hx hin
        unfold spansDisjoint at far
        omega
    · rw [ite_eq_right (fun h => c h.2), ite_eq_right c]
      exact readU64_zero_of_span slots (by omega) hz13
  refine ⟨?_, fun x hx => (FL.out x hx).trans (pre P13 x hx)⟩
  simp only [VaultRec.read, initVault, ixWords, keepFirst, Nat.reduceAdd, eMagic, eBump, eCount, ePerc, eDex,
    ePfl, eFee, eMatcher, eLock, eCap, eMin, eDelay, eZero PvOff.totalShares (by decide) (by decide),
    eZero PvOff.totalDeposited (by decide) (by decide), eZero PvOff.totalTakeoverFees (by decide) (by decide),
    eZero PvOff.totalTakeoverCount (by decide) (by decide),
    eZero PvOff.totalPendingShares (by decide) (by decide), slot 0 (by decide) 0 200 rfl rfl,
    slot 1 (by decide) 8 208 rfl rfl, slot 2 (by decide) 16 216 rfl rfl, slot 3 (by decide) 24 224 rfl rfl,
    slot 4 (by decide) 32 232 rfl rfl, slot 5 (by decide) 40 240 rfl rfl, slot 6 (by decide) 48 248 rfl rfl,
    slot 7 (by decide) 56 256 rfl rfl]

end Percolator.Verify.AbstractExactVaultSpecAdminInitRecord

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactVaultSpecAdminInitRecord."
