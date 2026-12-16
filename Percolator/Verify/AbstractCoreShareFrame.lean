/-
  Percolator.Verify.AbstractCoreShareFrame
  Deriving the companion share frame of a Core step from ownership isolation (Issue #176).

  A Core handler writes only Core-owned state accounts and SPL token accounts. `sharesOf track` reads only
  accounts owned by a tracked companion program, so when Core and the token programs are untracked
  (`CoreSep`), a Core step cannot change it. `sharesOf_eq_of_typed` is the generic argument: every key the
  step may dirty is a Dex / Market / Portfolio / SPL record of the pre-world (or untracked for another
  reason) and of the post-world, and every other key is `AcctUntouched`.
-/
import Percolator.Verify.AbstractCompShares
import Percolator.Verify.AbstractCoreHelpers
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCoreShareFrame

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractCompShares

/-- Core and both token programs are not tracked companion programs. -/
def CoreSep (coreId : Pubkey) (track : List Pubkey) : Prop :=
  coreId ∉ track ∧ splTokenProgId ∉ track ∧ splToken2022ProgId ∉ track

/-- `k` is a Core record or an initialized SPL token account of the abstract world. -/
inductive Typed (w : AbstractWorld) (k : Pubkey) : Prop where
  | dex {d : Dex} : w.dex k = some d → Typed w k
  | mkt {m : Market} : w.markets k = some m → Typed w k
  | pfl {p : PortfolioState} : w.portfolios k = some p → Typed w k
  | spl {b : Nat} : w.splBalances k = some b → Typed w k

theorem sharesOf_none_of_owner {track : List Pubkey} {c : AccountDb} {k : Pubkey}
    (h : ∀ a, c.accts k = some a → a.owner ∉ track) : sharesOf track c k = none := by
  unfold sharesOf
  cases hLk : c.accts k with
  | none => rfl
  | some a => exact shareRecOf_untracked (h a hLk)

/-- A typed key of a world related to `c` holds no tracked share record in `c`. -/
theorem sharesOf_none_of_typed {coreId : Pubkey} {track : List Pubkey} {c : AccountDb} {w : AbstractWorld}
    {k : Pubkey} (hR : AbsRel coreId c w) (hSep : CoreSep coreId track) (hT : Typed w k) :
    sharesOf track c k = none := by
  refine sharesOf_none_of_owner fun a ha => ?_
  rcases hT with hD | hM | hP | hS
  · obtain ⟨a0, ha0, hIs, _⟩ := (hR.dexRel k _).mp hD
    obtain rfl := Option.some.inj (ha.symm.trans ha0)
    exact hIs.1 ▸ hSep.1
  · obtain ⟨a0, ha0, hIs, _⟩ := (hR.mktRel k _).mp hM
    obtain rfl := Option.some.inj (ha.symm.trans ha0)
    exact hIs.1 ▸ hSep.1
  · obtain ⟨a0, ha0, hIs, _⟩ := (hR.pflRel k _).mp hP
    obtain rfl := Option.some.inj (ha.symm.trans ha0)
    exact hIs.1 ▸ hSep.1
  · obtain ⟨a0, ha0, hIs, _⟩ := (hR.splRel k _).mp hS
    obtain rfl := Option.some.inj (ha.symm.trans ha0)
    exact hIs.1 ▸ hSep.2.1

/-- An untouched key keeps its share record. -/
theorem sharesOf_untouched {track : List Pubkey} {c c' : AccountDb} {k : Pubkey}
    (h : AcctUntouched c c' k) : sharesOf track c' k = sharesOf track c k := by
  unfold sharesOf
  cases hLk : c.accts k with
  | some a =>
    obtain ⟨a', ha', hO, hD⟩ := h.1 a hLk
    simp only [ha', Option.bind_some, shareRecOf_congr hO hD]
  | none =>
    cases hLk' : c'.accts k with
    | none => rfl
    | some a' => simp only [Option.bind_some, Option.bind_none, shareRecOf_empty (h.2 hLk a' hLk')]

/-- **Generic derived share frame**: untouched outside `D`, and every key of `D` holds no tracked share
    record before and after, gives `sharesOf` unchanged. -/
theorem sharesOf_eq_of_dirty {track : List Pubkey} {c c' : AccountDb} {D : Pubkey → Prop}
    (hFr : ∀ k, ¬ D k → AcctUntouched c c' k) (hPre : ∀ k, D k → sharesOf track c k = none)
    (hPost : ∀ k, D k → sharesOf track c' k = none) : sharesOf track c' = sharesOf track c := by
  funext k
  by_cases hk : D k
  · rw [hPre k hk, hPost k hk]
  · exact sharesOf_untouched (hFr k hk)

/-- The typed form used by Core steps: dirty keys are typed in the pre-world and in the post-world. -/
theorem sharesOf_eq_of_typed {coreId : Pubkey} {track : List Pubkey} {c c' : AccountDb}
    {w w' : AbstractWorld} {D : Pubkey → Prop} (hSep : CoreSep coreId track)
    (hR : AbsRel coreId c w) (hR' : AbsRel coreId c' w') (hFr : ∀ k, ¬ D k → AcctUntouched c c' k)
    (hPre : ∀ k, D k → Typed w k) (hPost : ∀ k, D k → Typed w' k) :
    sharesOf track c' = sharesOf track c :=
  sharesOf_eq_of_dirty hFr (fun k hk => sharesOf_none_of_typed hR hSep (hPre k hk))
    (fun k hk => sharesOf_none_of_typed hR' hSep (hPost k hk))

/-- An account whose leading magic word is not one of the four share magics holds no share record. -/
theorem shareRecOf_none_of_magic {track : List Pubkey} {a : ChainAcct}
    (h1 : byteArrayReadU32 a.data 0 ≠ InsuranceModule.MAGIC_INS_POOL)
    (h2 : byteArrayReadU32 a.data 0 ≠ InsuranceModule.MAGIC_INS_RECPT)
    (h3 : byteArrayReadU32 a.data 0 ≠ PercolatorVault.MAGIC_PVAULT)
    (h4 : byteArrayReadU32 a.data 0 ≠ PercolatorVault.MAGIC_PVREC) : shareRecOf track a = none := by
  simp only [shareRecOf, h1, h2, h3, h4, and_false, ite_false, ite_self]

/-- Share frame from an `AgaveAuto.AccountFrame` whose dirty keys hold no share record before or after. -/
theorem sharesOf_eq_of_accountFrame {track : List Pubkey} {c c' : AccountDb} {D : Pubkey → Prop}
    (hAg : AgaveAuto.AccountFrame c c' D) (hPre : ∀ k, D k → sharesOf track c k = none)
    (hPost : ∀ k, D k → sharesOf track c' k = none) : sharesOf track c' = sharesOf track c := by
  funext k
  by_cases hk : D k
  · rw [hPre k hk, hPost k hk]
  · exact sharesOf_frame_at hAg hk

/-- A share record exists only on a tracked-owned account of at least 4 bytes whose magic is a share
    magic (in particular not the matcher return magic `MAGIC_MRET`). -/
theorem shareRecOf_some_facts {track : List Pubkey} {a : ChainAcct} {r : ShareRec}
    (h : shareRecOf track a = some r) :
    a.owner ∈ track ∧ 4 ≤ a.data.size ∧ byteArrayReadU32 a.data 0 ≠ MAGIC_MRET := by
  by_cases hT : a.owner ∈ track
  · refine ⟨hT, ?_, fun hM => ?_⟩
    · by_cases hS : 4 ≤ a.data.size
      · exact hS
      · have h1 : a.data.size ≠ InsuranceModule.InsPoolOff.size.toNat := fun e => hS (e ▸ by decide)
        have h2 : a.data.size ≠ InsuranceModule.InsRecOff.size.toNat := fun e => hS (e ▸ by decide)
        have h3 : a.data.size ≠ PercolatorVault.PvOff.size.toNat := fun e => hS (e ▸ by decide)
        have h4 : a.data.size ≠ PercolatorVault.PvRecOff.size.toNat := fun e => hS (e ▸ by decide)
        simp only [shareRecOf, hT, h1, h2, h3, h4, false_and, ite_true, ite_false, reduceCtorEq] at h
    · rw [shareRecOf_none_of_magic (hM ▸ by decide) (hM ▸ by decide) (hM ▸ by decide) (hM ▸ by decide)] at h
      exact nomatch h
  · rw [shareRecOf_untracked hT] at h
    exact nomatch h

/-- A 165-byte account (the SPL token account size) holds no share record. -/
theorem shareRecOf_none_of_size165 {track : List Pubkey} {a : ChainAcct} (h : a.data.size = 165) :
    shareRecOf track a = none := by
  have h1 : (165 : Nat) ≠ InsuranceModule.InsPoolOff.size.toNat := by decide
  have h2 : (165 : Nat) ≠ InsuranceModule.InsRecOff.size.toNat := by decide
  have h3 : (165 : Nat) ≠ PercolatorVault.PvOff.size.toNat := by decide
  have h4 : (165 : Nat) ≠ PercolatorVault.PvRecOff.size.toNat := by decide
  simp only [shareRecOf, h, h1, h2, h3, h4, false_and, ite_false, ite_self]

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreShareFrame."
end Percolator.Verify.AbstractCoreShareFrame
