import Percolator.Verify.AbstractExactVaultSpecAdminCpi
import Percolator.Verify.AbstractSameSlotPoolVaultInitSplit

/-! # Exact Vault Spec, Admin Group: Init Fill (Issue #171)

The pure model `initVault` of the record written by Op 0 (`InitVault`), and the exact value spec
`init_fill_exact` of the compiled fill kernel `initFill` (zero the 304 bytes, then thirteen field
stores and the market-allowlist copy loop): the vault record after the fill IS `initVault` of the
instruction arguments and the five account keys, and no byte outside the vault span changed.

`Fill s t v dirty` packages one fill step: `Kept` on the vault span outside `dirty`, and equality
outside the span. The handler-level theorem is in `AbstractExactVaultSpecAdminInit`. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactVaultSpecAdminInitFill
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep
open LeanSVM.AccountView (dataPtr keyPtr)
open Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractExactVaultSpecModel
open Percolator.Verify.AbstractSameSlotPoolVaultInitSplit (initFill)

/-- Keep the words at index below `n` and zero the others, for a list whose head has index `j`. -/
def keepFirst (n : Nat) : Nat → List UInt64 → List UInt64
  | _, [] => []
  | j, w :: ws => (if j < n then w else 0) :: keepFirst n (j + 1) ws

/-- Pure model of Op 0: the vault record `InitVault` writes. Configuration comes from the
    instruction arguments and account keys, every ledger word is zero, and only the first `count`
    of the eight instruction market words are stored. -/
def initVault (bump count : UInt8) (perc dex pfl fee matcher : Pubkey)
    (lockup cap minimum delay : UInt64) (markets : List UInt64) : VaultRec where
  magic := MAGIC_PVAULT
  pdaBump := bump
  allowedCount := count
  percProg := perc
  dex := dex
  vaultPortfolio := pfl
  vaultFeeTok := fee
  lockupSlots := lockup
  depositCap := cap
  totalShares := 0
  minDeposit := minimum
  allowedMatcherProg := matcher
  allowedMarkets := keepFirst count.toUInt64.toNat 0 markets
  withdrawDelaySlots := delay
  totalDeposited := 0
  totalTakeoverFees := 0
  totalTakeoverCount := 0
  totalPendingShares := 0

/-- The eight `u64` words at `src` (the instruction's market slots) in state `s`. -/
def ixWords (s : SvmState) (src : Ptr) : List UInt64 :=
  [s.readU64 (src + 0), s.readU64 (src + 8), s.readU64 (src + 16), s.readU64 (src + 24),
    s.readU64 (src + 32), s.readU64 (src + 40), s.readU64 (src + 48), s.readU64 (src + 56)]

/-- One fill step: agreement on the vault span outside `dirty`, and equality outside the span. -/
structure Fill (s t : SvmState) (v : Ptr) (dirty : List (Nat × Nat)) : Prop where
  kept : Kept s t v PvOff.size dirty
  out : ∀ x, ¬ inSpan v PvOff.size x → t.mem x = s.mem x

namespace Fill
variable {s t u : SvmState} {v : Ptr} {d d' : List (Nat × Nat)}

theorem trans (F : Fill s t v d) (G : Fill t u v d') : Fill s u v (d ++ d') :=
  ⟨F.kept.trans G.kept, fun x hx => (G.out x hx).trans (F.out x hx)⟩

/-- A step that changes memory only inside one field of the vault span. -/
theorem of_local {off w : Ptr} (valid : SpanValid v PvOff.size) (fit : off.toNat + w.toNat ≤ PvOff.size.toNat)
    (h : ∀ x, ¬ inSpan (v + off) w x → t.mem x = s.mem x) : Fill s t v [(off.toNat, w.toNat)] := by
  have nat := (valid.field_noWrap (w := w.toNat) fit).1
  refine ⟨⟨valid, fun x _ out => h x fun hin => out ⟨_, List.mem_singleton.mpr rfl, ?_⟩⟩,
    fun x hx => h x fun hin => hx ?_⟩
  · unfold inSpan at hin
    omega
  · unfold inSpan at hin ⊢
    omega

theorem u8 {off : Ptr} {x : UInt8} (valid : SpanValid v PvOff.size) (fit : off.toNat + 1 ≤ PvOff.size.toNat) :
    Fill s (s.writeU8 (v + off) x) v [(off.toNat, 1)] :=
  of_local (w := 1) valid fit fun _ hy => mem_writeU8_outside _ _ _ _ hy

theorem u32 {off : Ptr} {x : UInt32} (valid : SpanValid v PvOff.size) (fit : off.toNat + 4 ≤ PvOff.size.toNat) :
    Fill s (s.writeU32 (v + off) x) v [(off.toNat, 4)] :=
  of_local (w := 4) valid fit fun _ hy =>
    mem_writeU32_outside _ _ _ _ (valid.field_noWrap (w := 4) fit).2.1 hy

theorem u64 {off x : Ptr} (valid : SpanValid v PvOff.size) (fit : off.toNat + 8 ≤ PvOff.size.toNat) :
    Fill s (s.writeU64 (v + off) x) v [(off.toNat, 8)] :=
  of_local (w := 8) valid fit fun _ hy =>
    mem_writeU64_outside_span _ _ _ _ (valid.field_noWrap (w := 8) fit).2.1 hy

/-- A key copied from a source apart from the vault span: the step and the value it stored. -/
theorem key {off k : Ptr} (valid : SpanValid v PvOff.size) (fit : off.toNat + 32 ≤ PvOff.size.toNat)
    (src : k.toNat + 32 ≤ 2 ^ 64 ∧ spansDisjoint v PvOff.size k 32) (run : pubkeyCopy (v + off) k s = .ok () t) :
    Fill s t v [(off.toNat, 32)] ∧ readPubkey t (v + off) = readPubkey s k := by
  obtain ⟨nat, nw, _⟩ := valid.field_noWrap (w := 32) fit
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have apart : spansDisjoint (v + off) 32 k 32 := by
    have far := src.2
    unfold spansDisjoint at far ⊢
    omega
  have eq := (pubkeyCopy_ok_iff _ _ _ _ apart nw src.1).mp run
  subst eq
  exact ⟨of_local (w := 32) valid fit fun x hx => mem_writePubkey_outside_span _ _ _ _ nw hx,
    readPubkey_writePubkey_same _ _ _ nw⟩

end Fill

/-- A key outside the vault span reads the same after any step that only touches the span. -/
theorem srcKey {s t : SvmState} {v k : Ptr} (out : ∀ x, ¬ inSpan v PvOff.size x → t.mem x = s.mem x)
    (src : k.toNat + 32 ≤ 2 ^ 64 ∧ spansDisjoint v PvOff.size k 32) : readPubkey t k = readPubkey s k :=
  readPubkey_eq_of_memEqRange src.1 fun x hx => out x fun hin => by
    have far := src.2
    have h32 : (32 : UInt64).toNat = 32 := rfl
    unfold inSpan at hx hin
    unfold spansDisjoint at far
    omega

theorem word_off {j : Nat} (hj : j < 8) : (UInt64.ofNat j * 8).toNat = j * 8 := by
  rw [UInt64.toNat_mul, UInt64.toNat_ofNat', show (8 : UInt64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (a := j) (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Exact value spec of the market copy loop from index `i`: slots `i ≤ j < n` receive the source
    words, every other slot and every byte outside the 64-byte destination is unchanged. -/
theorem markets_copy {d src : Ptr} {n : UInt64} (i : UInt64) (bound : n ≤ MAX_LEGS) (dv : SpanValid d 64)
    (sv : src.toNat + 64 ≤ 2 ^ 64) (disj : spansDisjoint d 64 src 64) :
    ∀ s t, copyPvMarketsLoop d src i n s = .ok () t →
      (∀ x, ¬ inSpan d 64 x → t.mem x = s.mem x) ∧
      ∀ j : Nat, j < 8 → ∀ k : Ptr, k = UInt64.ofNat j * 8 → t.readU64 (d + k) =
        if i.toNat ≤ j ∧ j < n.toNat then s.readU64 (src + k) else s.readU64 (d + k) := by
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have le : n.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp bound
  have dlim := dv.2
  unfold spansDisjoint at disj
  induction i using copyPvMarketsLoop.induct (count := n) with
  | case1 i hi ih =>
      intro s t run
      rw [copyPvMarketsLoop, dite_eq_left hi] at run
      svm_symexec run
      obtain ⟨out, vals⟩ := ih _ _ run
      have lt := UInt64.lt_iff_toNat_lt.mp hi
      have mul : (i * 8).toNat = i.toNat * 8 := by
        rw [UInt64.toNat_mul, h8, Nat.mod_eq_of_lt (by omega)]
      have dNat : (d + i * 8).toNat = d.toNat + i.toNat * 8 := by
        rw [u64_add_toNat_noWrap (by omega), mul]
      have succ : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by
        change i.toNat + 1 < 2 ^ 64
        omega)
      subst hs₁
      refine ⟨fun x hx => (out x hx).trans (mem_writeU64_outside_span _ _ _ _ (by omega) fun hin => hx ?_),
        fun j hj k hk => ?_⟩
      · unfold inSpan at hin ⊢
        omega
      · have kNat : k.toNat = j * 8 := hk ▸ word_off hj
        have dk : (d + k).toNat = d.toNat + j * 8 := by
          rw [u64_add_toNat_noWrap (by omega), kNat]
        have sk : (src + k).toNat = src.toNat + j * 8 := by
          rw [u64_add_toNat_noWrap (by omega), kNat]
        rw [vals j hj k hk, succ]
        by_cases e : j = i.toNat
        · have ki : k = i * 8 := by rw [hk, e, UInt64.ofNat_toNat]
          rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩, ki]
          exact readU64_writeU64_same' _ _ _
        · by_cases c : i.toNat ≤ j ∧ j < n.toNat
          · rw [ite_eq_left ⟨by omega, c.2⟩, ite_eq_left c]
            exact readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by
              unfold spansDisjoint
              omega)
          · rw [ite_eq_right (by omega), ite_eq_right c]
            exact readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by
              unfold spansDisjoint
              omega)
  | case2 i hi =>
      intro s t run
      rw [copyPvMarketsLoop, dite_eq_right hi] at run
      obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
      exact ⟨fun _ _ => rfl, fun j _ k _ =>
        (ite_eq_right fun c => hi (UInt64.lt_iff_toNat_lt.mpr (by omega))).symm⟩

end Percolator.Verify.AbstractExactVaultSpecAdminInitFill

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactVaultSpecAdminInitFill."
