import Percolator.Verify.AbstractReduceOnlyMatcherCpi
import Percolator.Verify.AbstractTradeWire3
import Percolator.Verify.AbstractVaultLpDeferredCpi

/-!
Compiled `matcherFront`, `matcherCpiWire`, `validateMatcherHeader`, and `matcherBackSetup`
wire facts for Core Op 23 (Issue #131, Astra 6.3 Finding #5).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpOracleAmmWire

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractTradeWire3 Percolator.Verify.AbstractReduceOnlyMatcherFront

private theorem notIn {p x : Ptr} {n : Nat} (h : x.toNat < p.toNat ∨ p.toNat + n ≤ x.toNat) :
    ¬ inSpanNat p n x := fun hin => h.elim (Nat.not_lt.mpr hin.1) (Nat.not_le.mpr hin.2)

private theorem add8 {p : Ptr} (h : p.toNat + 16 ≤ 2 ^ 64) : (p + 8).toNat = p.toNat + 8 :=
  u64_add_toNat_noWrap (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) h)

/-- One optional `(meta, accountInfo)` wire slot: stack, handler, readback, and two-span frame. -/
private theorem optSlot_spec {α : Type} {c : Prop} [Decidable c] {m i : Ptr} {a : AccountView}
    {k : SolanaM α} {r : α} {s t : SvmState}
    (hm : m.toNat + 16 ≤ 2 ^ 64) (hi : i.toNat + 56 ≤ 2 ^ 64) (hd : m.toNat + 10 ≤ i.toNat)
    (h : (if c then CPI.writeMeta m a 0 0 >>= fun _ => CPI.writeAccountInfo i a >>= fun _ => k else k) s =
      .ok r t) :
    ∃ u, u.stackSp = s.stackSp ∧ u.cpiHandler = s.cpiHandler ∧
      (c → u.mem (m + 8) = 0 ∧ u.readU64 m = AccountView.keyPtr a) ∧
      (∀ x : Ptr, ¬ inSpanNat m 10 x → ¬ inSpanNat i 51 x → u.mem x = s.mem x) ∧ k u = .ok r t := by
  split at h
  · obtain ⟨_, v, hM, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, u, hI, h⟩ := (bind_ok_iff ..).mp h
    have hU := writeMeta_ok_spec m a 0 0 _ _ hm hM
    have hV := writeAccountInfo_ok_spec i a _ _ hi hI
    have h8 := add8 hm
    have hK (x : Ptr) (hx : inSpanNat m 10 x) : u.mem x = v.mem x :=
      hV.2.2.2.2.2.2.2.2.2.2.2 x (notIn (Or.inl (Nat.lt_of_lt_of_le hx.2 hd)))
    exact ⟨u, hV.1.trans hU.1, hV.2.1.trans hU.2.1, fun _ => ⟨(hK _ ⟨by omega, by omega⟩).trans hU.2.2.2.2.2.1,
      (readU64_eq_of_mem_agree (by omega) fun x hx =>
        hK x ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (by omega)⟩).trans hU.2.2.2.2.1⟩,
      fun x h1 h2 => (hV.2.2.2.2.2.2.2.2.2.2.2 x h2).trans (hU.2.2.2.2.2.2.2 x h1), h⟩
  · rename_i hNe
    exact ⟨s, rfl, rfl, fun hc => absurd hc hNe, fun _ _ _ => rfl, h⟩

/-- Exact stack, memory-frame, and decoded slot-0 CPI wire specification of `matcherCpiWire`. -/
theorem matcherCpiWire_spec {prog ctx extra lp req : Ptr} {packed : UInt64}
    {w : Ptr × Ptr × UInt64} {s t : SvmState}
    (hRoom : 256 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCtxAbove : STACK_MEM_HI.toNat ≤ ctx.toNat) (hCtxNW : ctx.toNat + 88 ≤ 2 ^ 64)
    (h : matcherCpiWire prog ctx extra lp req packed s = .ok w t) :
    let buf := s.stackSp - 256
    t.stackSp = buf ∧ t.cpiHandler = s.cpiHandler ∧
    w = (buf, buf + 88, packed &&& 3) ∧
    (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x) ∧
    t.readU64 buf = AccountView.keyPtr prog ∧
    t.readU64 (buf + 8) = buf + 40 ∧
    t.readU64 (buf + 16) = packed &&& 3 ∧
    t.readU64 (buf + 40) = AccountView.keyPtr ctx ∧
    t.mem (buf + 40 + 8) = 1 ∧
    t.readU64 (buf + 88) = AccountView.keyPtr ctx ∧
    t.readU64 (buf + 88 + 8) = ctx + ABI.accLamportsOffset ∧
    t.readU64 (buf + 88 + 16) = s.readU64 (ctx + ABI.accDataLenOffset) ∧
    t.readU64 (buf + 88 + 24) = AccountView.dataPtr ctx ∧
    t.readU64 (buf + 88 + 32) = AccountView.ownerPtr ctx ∧
    (packed &&& 3 = 3 → t.mem (buf + 56 + 8) = 0 ∧ t.mem (buf + 72 + 8) = 0 ∧
      t.readU64 (buf + 72) = AccountView.keyPtr lp) := by
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  unfold matcherCpiWire at h
  obtain ⟨buf, s1, hAl, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hb, rfl⟩ := (stackAlloc_ok_iff 256 buf s s1).mp hAl
  have hb' : s.stackSp - 256 = buf := hb.symm
  have hBuf : buf.toNat + 256 = s.stackSp.toNat := by
    rw [← hb', u64_sub_toNat_noWrap (show (256 : UInt64).toNat ≤ _ from hRoom)]
    exact Nat.sub_add_cancel hRoom
  have hAdd (c : UInt64) (hc : c.toNat ≤ 256) : (buf + c).toNat = buf.toNat + c.toNat :=
    u64_add_toNat_noWrap (by omega)
  have h40 := hAdd 40 (by decide)
  have h56 := hAdd 56 (by decide)
  have h72 := hAdd 72 (by decide)
  have h88 := hAdd 88 (by decide)
  have h144 := hAdd 144 (by decide)
  have h200 := hAdd 200 (by decide)
  simp only [UInt64.reduceToNat] at h40 h56 h72 h88 h144 h200
  have h48 := add8 (p := buf + 40) (by omega)
  have h64 := add8 (p := buf + 56) (by omega)
  have h80 := add8 (p := buf + 72) (by omega)
  simp only [hb']
  simp only [u64_add_assoc, UInt64.reduceAdd] at h
  generalize hq48 : buf + 40 + 8 = p48 at *
  generalize hq64 : buf + 56 + 8 = p64 at *
  generalize hq80 : buf + 72 + 8 = p80 at *
  generalize buf + 40 = p40 at *
  generalize buf + 56 = p56 at *
  generalize buf + 72 = p72 at *
  generalize buf + 88 = p88 at *
  generalize buf + 144 = p144 at *
  generalize buf + 200 = p200 at *
  obtain ⟨_, s2, hM0, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hI0, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨s4, hSp4, hC4, hR4, hF4, h⟩ := optSlot_spec (by omega) (by omega) (by omega) h
  obtain ⟨s5, hSp5, hC5, hR5, hF5, h⟩ := optSlot_spec (by omega) (by omega) (by omega) h
  obtain ⟨_, s6, hIn, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
  obtain ⟨hSp2, hC2, -, -, hK2, hW2, -, hF2⟩ := writeMeta_ok_spec p40 ctx 1 0 _ _ (by omega) hM0
  obtain ⟨hSp3, hC3, -, -, hI0, hI8, hI16, hI24, hI32, -, -, hF3⟩ :=
    writeAccountInfo_ok_spec p88 ctx _ _ (by omega) hI0
  obtain ⟨hSp6, hC6, -, -, hX0, hX8, hX16, -, -, hF6⟩ :=
    writeInstruction_ok_spec buf _ _ _ _ _ _ _ (by omega) hIn
  clear hM0 hIn hAl
  have hStay (x : Ptr) (hx : buf.toNat + 40 ≤ x.toNat ∧ x.toNat < buf.toNat + 50 ∨
      buf.toNat + 88 ≤ x.toNat ∧ x.toNat < buf.toNat + 139) : t.mem x = s3.mem x :=
    (hF6 x (notIn (by omega))).trans ((hF5 x (notIn (by omega)) (notIn (by omega))).trans
      (hF4 x (notIn (by omega)) (notIn (by omega))))
  have hInfo (off : UInt64) (ho : off.toNat + 8 ≤ 51) :
      t.readU64 (p88 + off) = s3.readU64 (p88 + off) := by
    have hOff : (p88 + off).toNat = p88.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_mem_agree (by omega) fun x ⟨h1, h2⟩ => hStay x (Or.inr ⟨by omega, by omega⟩)
  refine ⟨hSp6.trans (hSp5.trans (hSp4.trans (hSp3.trans hSp2))),
    hC6.trans (hC5.trans (hC4.trans (hC3.trans hC2))), rfl, fun x hx => ?_, hX0, hX8, hX16,
    (readU64_eq_of_mem_agree (by omega) fun x ⟨h1, h2⟩ =>
      (hStay x (Or.inl ⟨by omega, by omega⟩)).trans (hF3 x (notIn (by omega)))).trans hK2,
    (hStay _ (by omega)).trans ((hF3 _ (notIn (by omega))).trans (hq48 ▸ hW2)), ?_,
    (hInfo 8 (by decide)).trans hI8, ?_, (hInfo 24 (by decide)).trans hI24,
    (hInfo 32 (by decide)).trans hI32, fun h3 => ?_⟩
  · rw [hF6 x (notIn (by omega)), hF5 x (notIn (by omega)) (notIn (by omega)),
      hF4 x (notIn (by omega)) (notIn (by omega)), hF3 x (notIn (by omega)), hF2 x (notIn (by omega))]
  · have h0 := hInfo 0 (by decide)
    rw [u64_add_0] at h0
    exact h0.trans hI0
  · have hOff : (ctx + ABI.accDataLenOffset).toNat = ctx.toNat + 80 :=
      u64_add_toNat_noWrap (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hCtxNW)
    exact (hInfo 16 (by decide)).trans (hI16.trans
      (readU64_eq_of_mem_agree (by omega) fun x ⟨h1, h2⟩ => hF2 x (notIn (by omega))))
  · exact ⟨(hF6 _ (notIn (by omega))).trans ((hF5 _ (notIn (by omega)) (notIn (by omega))).trans
        (hq64 ▸ (hR4 (h3.symm ▸ (by decide : (3 : UInt64) ≥ 2))).1)),
      (hF6 _ (notIn (by omega))).trans (hq80 ▸ (hR5 (beq_iff_eq.mpr h3)).1),
      (readU64_eq_of_mem_agree (by omega) fun x ⟨h1, h2⟩ => hF6 x (notIn (by omega))).trans
        (hR5 (beq_iff_eq.mpr h3)).2⟩

#print axioms matcherCpiWire_spec

end Percolator.Verify.AbstractVaultLpOracleAmmWire

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpOracleAmmWire."
