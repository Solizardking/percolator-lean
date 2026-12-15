/-
  Percolator.Verify.AbstractCoreHelpers
  Shared `AbsRel` update bridges supporting the Layer-1 refinement theorems
  in `AbstractCoreStep`.
-/
import Percolator.Verify.AbstractWorld
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCoreHelpers

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld

/-! ## Generic `AbsRel` Pointwise Update Helpers -/

/-- Key of the `i`-th transaction account meta (or `Pubkey.zero` if out of bounds). -/
def metaKeyOrZero (metas : List TxAccMeta) (i : Nat) : Pubkey :=
  (metas[i]?).map TxAccMeta.key |>.getD Pubkey.zero
theorem metaKeyOrZero_eq_bundle_key {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix pid k)
    (i : Fin k) : metaKeyOrZero metas i.val = b.key i := by
  unfold metaKeyOrZero TxSlotBundle.key TxSlotBundle.accMeta
  rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le i.isLt b.hLen)]
  rfl
/-- Per-DEX classic-SPL vault precondition: if `kD` is a `progId` DEX in `c`, its vault is SPL Token v1. -/
def SingleDexHasVaultSpl (progId : Pubkey) (c : AccountDb) (kD : Pubkey) : Prop :=
  ∀ a, c.accts kD = some a → IsDexAcct progId a →
    ∃ vA, c.accts (dexOf a).vaultPda = some vA ∧ vA.isInitSplTokenV1
/-- Lift `SingleDexHasVaultSpl` at `kD` from `AccountDb` to `AbstractWorld` under `AbsRel`. -/
theorem lift_single_vault_spl {progId : Pubkey} {c : AccountDb} {w : AbstractWorld} {kD : Pubkey}
    (hR : AbsRel progId c w) (hV : SingleDexHasVaultSpl progId c kD) :
    ∀ d, w.dex kD = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal := fun d hd =>
  let ⟨a, ha, hIs, he⟩ := (hR.dexRel kD d).mp hd
  let ⟨vA, hvLk, hvSpl⟩ := hV a ha hIs
  ⟨vA.splAmount.toNat, (hR.splRel _ _).mpr (he ▸ ⟨vA, hvLk, hvSpl, rfl⟩)⟩
/-- A key `k` has constant account data size `n` in both `c` and `c'`. -/
def AcctHasSize (c c' : AccountDb) (k : Pubkey) (n : Nat) : Prop :=
  ∃ a a', c.accts k = some a ∧ c'.accts k = some a' ∧ a.data.size = n ∧ a'.data.size = n
/-- A key `k` is untouched between `c` and `c'` for `AbsRel` purposes. -/
def AcctUntouched (c c' : AccountDb) (k : Pubkey) : Prop :=
  (∀ a, c.accts k = some a →
    ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) ∧
  (c.accts k = none → ∀ a', c'.accts k = some a' → a'.data.size = 0)
theorem dex_rel_of_other {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld} {k : Pubkey}
    (hR : AbsRel progId c w)
    (hCase : AcctUntouched c c' k ∨ ∃ n, n ≠ 136 ∧ AcctHasSize c c' k n) (d : Dex) :
    w.dex k = some d ↔ ∃ x, c'.accts k = some x ∧ IsDexAcct progId x ∧ dexOf x = d := by
  rcases hCase with ⟨hP, hN⟩ | ⟨n, hne, a, a', ha, ha', h1, h2⟩
  · exact dex_unchanged_at hR hP hN d
  · rw [hR.dexRel]
    exact acct_disjoint_at ha ha'
      (fun h => hne (h1.symm.trans (dex_size_val ▸ h.1.2.1)))
      (fun h => hne (h2.symm.trans (dex_size_val ▸ h.1.2.1)))
theorem mkt_rel_of_other {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld} {k : Pubkey}
    (hR : AbsRel progId c w)
    (hCase : AcctUntouched c c' k ∨ ∃ n, n ≠ 464 ∧ AcctHasSize c c' k n) (m : Market) :
    w.markets k = some m ↔ ∃ x, c'.accts k = some x ∧ IsMktAcct progId x ∧ mktOf x = m := by
  rcases hCase with ⟨hP, hN⟩ | ⟨n, hne, a, a', ha, ha', h1, h2⟩
  · exact mkt_unchanged_at hR hP hN m
  · rw [hR.mktRel]
    exact acct_disjoint_at ha ha'
      (fun h => hne (h1.symm.trans (mkt_size_val ▸ h.1.2.1)))
      (fun h => hne (h2.symm.trans (mkt_size_val ▸ h.1.2.1)))

theorem pfl_rel_of_other {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld} {k : Pubkey}
    (hR : AbsRel progId c w)
    (hCase : AcctUntouched c c' k ∨ ∃ n, n ≠ 976 ∧ AcctHasSize c c' k n) (p : PortfolioState) :
    w.portfolios k = some p ↔
      ∃ x, c'.accts k = some x ∧ IsPflAcct progId x ∧ pflOf x = p.hdr ∧
        ∀ j : Fin 8, legOf x j.val = p.legs j := by
  rcases hCase with ⟨hP, hN⟩ | ⟨n, hne, a, a', ha, ha', h1, h2⟩
  · exact pfl_unchanged_at hR hP hN p
  · rw [hR.pflRel]
    exact acct_disjoint_at ha ha'
      (fun h => hne (h1.symm.trans (pfl_size_val ▸ h.1.2.1)))
      (fun h => hne (h2.symm.trans (pfl_size_val ▸ h.1.2.1)))

theorem spl_rel_of_other {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld} {k : Pubkey}
    (hR : AbsRel progId c w)
    (hCase : AcctUntouched c c' k ∨ ∃ n, n ≠ 165 ∧ AcctHasSize c c' k n) (bal : Nat) :
    w.splBalances k = some bal ↔
      ∃ x, c'.accts k = some x ∧ x.isInitSplTokenV1 ∧ x.splAmount.toNat = bal := by
  rcases hCase with ⟨hP, hN⟩ | ⟨n, hne, a, a', ha, ha', h1, h2⟩
  · exact spl_unchanged_at hR hP hN bal
  · rw [hR.splRel]
    exact acct_disjoint_at ha ha'
      (fun h => hne (h1.symm.trans h.1.2.1))
      (fun h => hne (h2.symm.trans h.1.2.1))

private theorem dex_upd_map {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld}
    {kDex k : Pubkey} {aD' : ChainAcct} {d' : Dex} (hR : AbsRel progId c w)
    (hD' : c'.accts kDex = some aD') (hIsD' : IsDexAcct progId aD') (hRdD' : dexOf aD' = d')
    (hOther : k ≠ kDex → AcctUntouched c c' k ∨ ∃ n, n ≠ 136 ∧ AcctHasSize c c' k n) (d : Dex) :
    mapUpdate w.dex kDex d' k = some d ↔
      ∃ x, c'.accts k = some x ∧ IsDexAcct progId x ∧ dexOf x = d := by
  by_cases h0 : k = kDex
  · subst h0
    rw [mapUpdate_self]
    exact acct_updated_at hD' hIsD' hRdD' d
  · rw [mapUpdate_ne _ _ h0]
    exact dex_rel_of_other hR (hOther h0) d

private theorem mkt_upd_map {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld}
    {kMkt k : Pubkey} {aM' : ChainAcct} {m' : Market} (hR : AbsRel progId c w)
    (hM' : c'.accts kMkt = some aM') (hIsM' : IsMktAcct progId aM') (hRdM' : mktOf aM' = m')
    (hOther : k ≠ kMkt → AcctUntouched c c' k ∨ ∃ n, n ≠ 464 ∧ AcctHasSize c c' k n) (m : Market) :
    mapUpdate w.markets kMkt m' k = some m ↔
      ∃ x, c'.accts k = some x ∧ IsMktAcct progId x ∧ mktOf x = m := by
  by_cases h0 : k = kMkt
  · subst h0
    rw [mapUpdate_self]
    exact acct_updated_at hM' hIsM' hRdM' m
  · rw [mapUpdate_ne _ _ h0]
    exact mkt_rel_of_other hR (hOther h0) m

private theorem pfl_upd_map {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld}
    {kPfl k : Pubkey} {aP' : ChainAcct} {p' : PortfolioState} (hR : AbsRel progId c w)
    (hP' : c'.accts kPfl = some aP') (hIsP' : IsPflAcct progId aP')
    (hH : pflOf aP' = p'.hdr) (hL : ∀ j : Fin 8, legOf aP' j.val = p'.legs j)
    (hOther : k ≠ kPfl → AcctUntouched c c' k ∨ ∃ n, n ≠ 976 ∧ AcctHasSize c c' k n)
    (p : PortfolioState) :
    mapUpdate w.portfolios kPfl p' k = some p ↔
      ∃ x, c'.accts k = some x ∧ IsPflAcct progId x ∧ pflOf x = p.hdr ∧
        ∀ j : Fin 8, legOf x j.val = p.legs j := by
  by_cases h0 : k = kPfl
  · subst h0
    rw [mapUpdate_self]
    constructor
    · intro h
      cases h
      exact ⟨aP', hP', hIsP', hH, hL⟩
    · rintro ⟨a, ha, -, hH', hL'⟩
      have hEq := Option.some.inj (ha.symm.trans hP')
      subst hEq
      cases p'
      cases p
      congr 2
      · exact hH.symm.trans hH'
      · funext j
        exact (hL j).symm.trans (hL' j)
  · rw [mapUpdate_ne _ _ h0]
    exact pfl_rel_of_other hR (hOther h0) p
/-- `AbsRel` update bridge for vault ops (Op 6 / Op 7): updates `Dex`, `Portfolio`, and two
    SPL Token v1 accounts `(kSrc, kDst)`. -/
theorem absRel_vault_step {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld}
    {kDex kPfl kSrc kDst : Pubkey} {aD aP aS aT aD' aP' aS' aT' : ChainAcct}
    {d' : Dex} {p' : PortfolioState} {srcBal' dstBal' : Nat}
    (hR : AbsRel progId c w) (hSlot : c'.slot = c.slot)
    (hD : c.accts kDex = some aD) (hDSz : aD.data.size = 136)
    (hP : c.accts kPfl = some aP) (hPSz : aP.data.size = 976)
    (hS : c.accts kSrc = some aS) (hSSz : aS.data.size = 165)
    (hT : c.accts kDst = some aT) (hTSz : aT.data.size = 165)
    (hD' : c'.accts kDex = some aD') (hIsD' : IsDexAcct progId aD') (hRdD' : dexOf aD' = d')
    (hP' : c'.accts kPfl = some aP') (hIsP' : IsPflAcct progId aP')
    (hHdrP' : pflOf aP' = p'.hdr) (hLegsP' : ∀ j : Fin 8, legOf aP' j.val = p'.legs j)
    (hS' : c'.accts kSrc = some aS') (hIsS' : aS'.isInitSplTokenV1) (hAmtS' : aS'.splAmount.toNat = srcBal')
    (hT' : c'.accts kDst = some aT') (hIsT' : aT'.isInitSplTokenV1) (hAmtT' : aT'.splAmount.toNat = dstBal')
    (hOth : ∀ k, k ≠ kDex → k ≠ kPfl → k ≠ kSrc → k ≠ kDst → AcctUntouched c c' k) :
    AbsRel progId c' { w with
      dex := mapUpdate w.dex kDex d'
      portfolios := mapUpdate w.portfolios kPfl p'
      splBalances := mapUpdate (mapUpdate w.splBalances kSrc srcBal') kDst dstBal' } := by
  have szD : AcctHasSize c c' kDex 136 := ⟨aD, aD', hD, hD', hDSz, dex_size_val ▸ hIsD'.2.1⟩
  have szP : AcctHasSize c c' kPfl 976 := ⟨aP, aP', hP, hP', hPSz, pfl_size_val ▸ hIsP'.2.1⟩
  have szS : AcctHasSize c c' kSrc 165 := ⟨aS, aS', hS, hS', hSSz, hIsS'.2.1⟩
  have szT : AcctHasSize c c' kDst 165 := ⟨aT, aT', hT, hT', hTSz, hIsT'.2.1⟩
  refine ⟨by rw [hSlot, hR.slotEq], fun k d => ?_, fun k m => ?_, fun k p => ?_, fun k bal => ?_⟩
  · exact dex_upd_map hR hD' hIsD' hRdD' (fun h0 => by
      by_cases h1 : k = kPfl
      · exact Or.inr ⟨976, by decide, h1 ▸ szP⟩
      · by_cases h2 : k = kSrc
        · exact Or.inr ⟨165, by decide, h2 ▸ szS⟩
        · by_cases h3 : k = kDst
          · exact Or.inr ⟨165, by decide, h3 ▸ szT⟩
          · exact Or.inl (hOth k h0 h1 h2 h3)) d
  · refine mkt_rel_of_other hR ?_ m
    by_cases h0 : k = kDex
    · exact Or.inr ⟨136, by decide, h0 ▸ szD⟩
    · by_cases h1 : k = kPfl
      · exact Or.inr ⟨976, by decide, h1 ▸ szP⟩
      · by_cases h2 : k = kSrc
        · exact Or.inr ⟨165, by decide, h2 ▸ szS⟩
        · by_cases h3 : k = kDst
          · exact Or.inr ⟨165, by decide, h3 ▸ szT⟩
          · exact Or.inl (hOth k h0 h1 h2 h3)
  · exact pfl_upd_map hR hP' hIsP' hHdrP' hLegsP' (fun h1 => by
      by_cases h0 : k = kDex
      · exact Or.inr ⟨136, by decide, h0 ▸ szD⟩
      · by_cases h2 : k = kSrc
        · exact Or.inr ⟨165, by decide, h2 ▸ szS⟩
        · by_cases h3 : k = kDst
          · exact Or.inr ⟨165, by decide, h3 ▸ szT⟩
          · exact Or.inl (hOth k h0 h1 h2 h3)) p
  · dsimp only
    by_cases h3 : k = kDst
    · subst h3
      rw [mapUpdate_self]
      exact acct_updated_at (P := ChainAcct.isInitSplTokenV1)
        (rd := fun a => a.splAmount.toNat) hT' hIsT' hAmtT' bal
    · rw [mapUpdate_ne _ _ h3]
      by_cases h2 : k = kSrc
      · subst h2
        rw [mapUpdate_self]
        exact acct_updated_at (P := ChainAcct.isInitSplTokenV1)
          (rd := fun a => a.splAmount.toNat) hS' hIsS' hAmtS' bal
      · rw [mapUpdate_ne _ _ h2]
        refine spl_rel_of_other hR ?_ bal
        by_cases h0 : k = kDex
        · exact Or.inr ⟨136, by decide, h0 ▸ szD⟩
        · by_cases h1 : k = kPfl
          · exact Or.inr ⟨976, by decide, h1 ▸ szP⟩
          · exact Or.inl (hOth k h0 h1 h2 h3)

/-- `AbsRel` update bridge for `ResolveMarket` (Op 16): updates `Dex` and `Market`. -/
theorem absRel_dexMkt_step {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld}
    {kDex kMkt : Pubkey} {aD aM aD' aM' : ChainAcct} {d' : Dex} {m' : Market}
    (hR : AbsRel progId c w) (hSlot : c'.slot = c.slot)
    (hD : c.accts kDex = some aD) (hDSz : aD.data.size = 136)
    (hM : c.accts kMkt = some aM) (hMSz : aM.data.size = 464)
    (hD' : c'.accts kDex = some aD') (hIsD' : IsDexAcct progId aD') (hRdD' : dexOf aD' = d')
    (hM' : c'.accts kMkt = some aM') (hIsM' : IsMktAcct progId aM') (hRdM' : mktOf aM' = m')
    (hOth : ∀ k, k ≠ kDex → k ≠ kMkt → AcctUntouched c c' k) :
    AbsRel progId c' { w with
      dex := mapUpdate w.dex kDex d'
      markets := mapUpdate w.markets kMkt m' } := by
  have szD : AcctHasSize c c' kDex 136 := ⟨aD, aD', hD, hD', hDSz, dex_size_val ▸ hIsD'.2.1⟩
  have szM : AcctHasSize c c' kMkt 464 := ⟨aM, aM', hM, hM', hMSz, mkt_size_val ▸ hIsM'.2.1⟩
  refine ⟨by rw [hSlot, hR.slotEq], fun k d => ?_, fun k m => ?_, fun k p => ?_, fun k bal => ?_⟩
  · exact dex_upd_map hR hD' hIsD' hRdD' (fun h0 => by
      by_cases h1 : k = kMkt
      · exact Or.inr ⟨464, by decide, h1 ▸ szM⟩
      · exact Or.inl (hOth k h0 h1)) d
  · exact mkt_upd_map hR hM' hIsM' hRdM' (fun h1 => by
      by_cases h0 : k = kDex
      · exact Or.inr ⟨136, by decide, h0 ▸ szD⟩
      · exact Or.inl (hOth k h0 h1)) m
  · refine pfl_rel_of_other hR ?_ p
    by_cases h0 : k = kDex
    · exact Or.inr ⟨136, by decide, h0 ▸ szD⟩
    · by_cases h1 : k = kMkt
      · exact Or.inr ⟨464, by decide, h1 ▸ szM⟩
      · exact Or.inl (hOth k h0 h1)
  · refine spl_rel_of_other hR ?_ bal
    by_cases h0 : k = kDex
    · exact Or.inr ⟨136, by decide, h0 ▸ szD⟩
    · by_cases h1 : k = kMkt
      · exact Or.inr ⟨464, by decide, h1 ▸ szM⟩
      · exact Or.inl (hOth k h0 h1)
/-- `AbsRel` update bridge for `ClaimResolved` (Op 17): updates `Dex`, `Market`, and `Portfolio`. -/
theorem absRel_dmp_step {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld}
    {kDex kMkt kPfl : Pubkey} {aD aM aP aD' aM' aP' : ChainAcct}
    {d' : Dex} {m' : Market} {p' : PortfolioState}
    (hR : AbsRel progId c w) (hSlot : c'.slot = c.slot)
    (hD : c.accts kDex = some aD) (hDSz : aD.data.size = 136)
    (hM : c.accts kMkt = some aM) (hMSz : aM.data.size = 464)
    (hP : c.accts kPfl = some aP) (hPSz : aP.data.size = 976)
    (hD' : c'.accts kDex = some aD') (hIsD' : IsDexAcct progId aD') (hRdD' : dexOf aD' = d')
    (hM' : c'.accts kMkt = some aM') (hIsM' : IsMktAcct progId aM') (hRdM' : mktOf aM' = m')
    (hP' : c'.accts kPfl = some aP') (hIsP' : IsPflAcct progId aP')
    (hHdrP' : pflOf aP' = p'.hdr) (hLegsP' : ∀ j : Fin 8, legOf aP' j.val = p'.legs j)
    (hOth : ∀ k, k ≠ kDex → k ≠ kMkt → k ≠ kPfl → AcctUntouched c c' k) :
    AbsRel progId c' { w with
      dex := mapUpdate w.dex kDex d'
      markets := mapUpdate w.markets kMkt m'
      portfolios := mapUpdate w.portfolios kPfl p' } := by
  have szD : AcctHasSize c c' kDex 136 := ⟨aD, aD', hD, hD', hDSz, dex_size_val ▸ hIsD'.2.1⟩
  have szM : AcctHasSize c c' kMkt 464 := ⟨aM, aM', hM, hM', hMSz, mkt_size_val ▸ hIsM'.2.1⟩
  have szP : AcctHasSize c c' kPfl 976 := ⟨aP, aP', hP, hP', hPSz, pfl_size_val ▸ hIsP'.2.1⟩
  refine ⟨by rw [hSlot, hR.slotEq], fun k d => ?_, fun k m => ?_, fun k p => ?_, fun k bal => ?_⟩
  · exact dex_upd_map hR hD' hIsD' hRdD' (fun h0 => by
      by_cases h1 : k = kMkt
      · exact Or.inr ⟨464, by decide, h1 ▸ szM⟩
      · by_cases h2 : k = kPfl
        · exact Or.inr ⟨976, by decide, h2 ▸ szP⟩
        · exact Or.inl (hOth k h0 h1 h2)) d
  · exact mkt_upd_map hR hM' hIsM' hRdM' (fun h1 => by
      by_cases h0 : k = kDex
      · exact Or.inr ⟨136, by decide, h0 ▸ szD⟩
      · by_cases h2 : k = kPfl
        · exact Or.inr ⟨976, by decide, h2 ▸ szP⟩
        · exact Or.inl (hOth k h0 h1 h2)) m
  · exact pfl_upd_map hR hP' hIsP' hHdrP' hLegsP' (fun h2 => by
      by_cases h0 : k = kDex
      · exact Or.inr ⟨136, by decide, h0 ▸ szD⟩
      · by_cases h1 : k = kMkt
        · exact Or.inr ⟨464, by decide, h1 ▸ szM⟩
        · exact Or.inl (hOth k h0 h1 h2)) p
  · refine spl_rel_of_other hR ?_ bal
    by_cases h0 : k = kDex
    · exact Or.inr ⟨136, by decide, h0 ▸ szD⟩
    · by_cases h1 : k = kMkt
      · exact Or.inr ⟨464, by decide, h1 ▸ szM⟩
      · by_cases h2 : k = kPfl
        · exact Or.inr ⟨976, by decide, h2 ▸ szP⟩
        · exact Or.inl (hOth k h0 h1 h2)
end Percolator.Verify.AbstractCoreHelpers
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreHelpers."
