/-
  Percolator.Verify.AbstractCoreTradeBridge
  Shared `AbsRel` update bridges for multi-portfolio trading (Op 11, Op 23) and
  reusable map-update helpers for SPL-fee liquidation (Op 12).
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCoreHelpers
import LeanSVM.Verify.Hygiene
namespace Percolator.Verify.AbstractCoreTradeBridge
open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers
/-! ## 1. Multi-Key Map Updates -/

/-- Apply a list of `(key, value)` updates to a functional map `Pubkey → Option α`. -/
def mapUpdateList {α : Type} (f : Pubkey → Option α) : List (Pubkey × α) → Pubkey → Option α
  | [], k => f k
  | (k0, v0) :: rest, k => if k = k0 then some v0 else mapUpdateList f rest k

theorem mapUpdateList_of_not_mem {α : Type} (f : Pubkey → Option α) (xs : List (Pubkey × α))
    {k : Pubkey} (h : ∀ p ∈ xs, p.1 ≠ k) : mapUpdateList f xs k = f k := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    have hne : k ≠ hd.1 := Ne.symm (h hd (List.mem_cons_self ..))
    simp only [mapUpdateList, hne, ↓reduceIte]
    exact ih fun p hp => h p (List.mem_cons_of_mem hd hp)

theorem mapUpdateList_mem {α : Type} (f : Pubkey → Option α) {xs : List (Pubkey × α)}
    (hNd : (xs.map Prod.fst).Nodup) {k : Pubkey} {v : α} (hMem : (k, v) ∈ xs) :
    mapUpdateList f xs k = some v := by
  induction xs with
  | nil => cases hMem
  | cons hd tl ih =>
    obtain ⟨hNotMem, hNdTl⟩ := List.nodup_cons.mp hNd
    rcases List.mem_cons.mp hMem with rfl | hTl
    · simp [mapUpdateList]
    · have hne : k ≠ hd.1 := fun eq => hNotMem (eq ▸ List.mem_map.mpr ⟨(k, v), hTl, rfl⟩)
      simp only [mapUpdateList, hne, ↓reduceIte]
      exact ih hNdTl hTl

/-! ## 2. Pointwise Update Helpers -/

theorem pfl_updated_at {progId : Pubkey} {c' : AccountDb} {k : Pubkey} {aP' : ChainAcct}
    {p' : PortfolioState} (hP' : c'.accts k = some aP') (hIsP' : IsPflAcct progId aP')
    (hH : pflOf aP' = p'.hdr) (hL : ∀ j : Fin 8, legOf aP' j.val = p'.legs j) (p : PortfolioState) :
    some p' = some p ↔
      ∃ x, c'.accts k = some x ∧ IsPflAcct progId x ∧ pflOf x = p.hdr ∧
        ∀ j : Fin 8, legOf x j.val = p.legs j := by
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

theorem dex_upd {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld}
    {kD k : Pubkey} {aD' : ChainAcct} {d' : Dex} (hR : AbsRel progId c w)
    (hD' : c'.accts kD = some aD') (hIsD' : IsDexAcct progId aD') (hRdD' : dexOf aD' = d')
    (hO : k ≠ kD → AcctUntouched c c' k ∨ ∃ n, n ≠ 136 ∧ AcctHasSize c c' k n) (d : Dex) :
    mapUpdate w.dex kD d' k = some d ↔ ∃ x, c'.accts k = some x ∧ IsDexAcct progId x ∧ dexOf x = d := by
  by_cases h0 : k = kD
  · subst h0
    rw [mapUpdate_self]
    exact acct_updated_at hD' hIsD' hRdD' d
  · rw [mapUpdate_ne _ _ h0]
    exact dex_rel_of_other hR (hO h0) d
theorem mkt_upd {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld}
    {kM k : Pubkey} {aM' : ChainAcct} {m' : Market} (hR : AbsRel progId c w)
    (hM' : c'.accts kM = some aM') (hIsM' : IsMktAcct progId aM') (hRdM' : mktOf aM' = m')
    (hO : k ≠ kM → AcctUntouched c c' k ∨ ∃ n, n ≠ 464 ∧ AcctHasSize c c' k n) (m : Market) :
    mapUpdate w.markets kM m' k = some m ↔ ∃ x, c'.accts k = some x ∧ IsMktAcct progId x ∧ mktOf x = m := by
  by_cases h0 : k = kM
  · subst h0
    rw [mapUpdate_self]
    exact acct_updated_at hM' hIsM' hRdM' m
  · rw [mapUpdate_ne _ _ h0]
    exact mkt_rel_of_other hR (hO h0) m
theorem pfl1_upd {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld}
    {k1 k : Pubkey} {a1' : ChainAcct} {p1' : PortfolioState} (hR : AbsRel progId c w)
    (h1' : c'.accts k1 = some a1') (hIs1' : IsPflAcct progId a1')
    (hH1' : pflOf a1' = p1'.hdr) (hL1' : ∀ j : Fin 8, legOf a1' j.val = p1'.legs j)
    (hO : k ≠ k1 → AcctUntouched c c' k ∨ ∃ n, n ≠ 976 ∧ AcctHasSize c c' k n) (p : PortfolioState) :
    mapUpdate w.portfolios k1 p1' k = some p ↔
      ∃ x, c'.accts k = some x ∧ IsPflAcct progId x ∧ pflOf x = p.hdr ∧
        ∀ j : Fin 8, legOf x j.val = p.legs j := by
  by_cases h1 : k = k1
  · subst h1
    rw [mapUpdate_self]
    exact pfl_updated_at h1' hIs1' hH1' hL1' p
  · rw [mapUpdate_ne _ _ h1]
    exact pfl_rel_of_other hR (hO h1) p
theorem pfl2_upd {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld}
    {k1 k2 k : Pubkey} {a1' a2' : ChainAcct} {p1' p2' : PortfolioState} (hR : AbsRel progId c w)
    (h1' : c'.accts k1 = some a1') (hIs1' : IsPflAcct progId a1')
    (hH1' : pflOf a1' = p1'.hdr) (hL1' : ∀ j : Fin 8, legOf a1' j.val = p1'.legs j)
    (h2' : c'.accts k2 = some a2') (hIs2' : IsPflAcct progId a2')
    (hH2' : pflOf a2' = p2'.hdr) (hL2' : ∀ j : Fin 8, legOf a2' j.val = p2'.legs j)
    (hO : k ≠ k1 → k ≠ k2 → AcctUntouched c c' k ∨ ∃ n, n ≠ 976 ∧ AcctHasSize c c' k n)
    (p : PortfolioState) :
    mapUpdate (mapUpdate w.portfolios k1 p1') k2 p2' k = some p ↔
      ∃ x, c'.accts k = some x ∧ IsPflAcct progId x ∧ pflOf x = p.hdr ∧
        ∀ j : Fin 8, legOf x j.val = p.legs j := by
  by_cases h2 : k = k2
  · subst h2
    rw [mapUpdate_self]
    exact pfl_updated_at h2' hIs2' hH2' hL2' p
  · rw [mapUpdate_ne _ _ h2]
    exact pfl1_upd hR h1' hIs1' hH1' hL1' (fun h1 => hO h1 h2) p
theorem spl2_upd {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld}
    {k1 k2 k : Pubkey} {a1' a2' : ChainAcct} {b1' b2' : Nat} (hR : AbsRel progId c w)
    (h1' : c'.accts k1 = some a1') (hIs1' : a1'.isInitSplTokenV1) (hA1' : a1'.splAmount.toNat = b1')
    (h2' : c'.accts k2 = some a2') (hIs2' : a2'.isInitSplTokenV1) (hA2' : a2'.splAmount.toNat = b2')
    (hO : k ≠ k1 → k ≠ k2 → AcctUntouched c c' k ∨ ∃ n, n ≠ 165 ∧ AcctHasSize c c' k n) (bal : Nat) :
    mapUpdate (mapUpdate w.splBalances k1 b1') k2 b2' k = some bal ↔
      ∃ x, c'.accts k = some x ∧ x.isInitSplTokenV1 ∧ x.splAmount.toNat = bal := by
  by_cases h2 : k = k2
  · subst h2
    rw [mapUpdate_self]
    exact acct_updated_at (P := ChainAcct.isInitSplTokenV1) (rd := fun a => a.splAmount.toNat)
      h2' hIs2' hA2' bal
  · rw [mapUpdate_ne _ _ h2]
    by_cases h1 : k = k1
    · subst h1
      rw [mapUpdate_self]
      exact acct_updated_at (P := ChainAcct.isInitSplTokenV1) (rd := fun a => a.splAmount.toNat)
        h1' hIs1' hA1' bal
    · rw [mapUpdate_ne _ _ h1]
      exact spl_rel_of_other hR (hO h1 h2) bal

/-! ## 3. `AbsRel` Bridge: Trade / Mode-1 Liquidation (Dex + Market + 2 Portfolios) -/

/-- `AbsRel` update bridge for bilateral trade (Op 11) and zero-fee mode-1 liquidation (Op 12). -/
theorem absRel_trade1_step {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld}
    {kDex kMkt kP1 kP2 : Pubkey} {aD aM aP1 aP2 aD' aM' aP1' aP2' : ChainAcct}
    {d' : Dex} {m' : Market} {p1' p2' : PortfolioState}
    (hR : AbsRel progId c w) (hSlot : c'.slot = c.slot)
    (hD : c.accts kDex = some aD) (hDSz : aD.data.size = 136)
    (hM : c.accts kMkt = some aM) (hMSz : aM.data.size = 464)
    (hP1 : c.accts kP1 = some aP1) (hP1Sz : aP1.data.size = 976)
    (hP2 : c.accts kP2 = some aP2) (hP2Sz : aP2.data.size = 976)
    (hD' : c'.accts kDex = some aD') (hIsD' : IsDexAcct progId aD') (hRdD' : dexOf aD' = d')
    (hM' : c'.accts kMkt = some aM') (hIsM' : IsMktAcct progId aM') (hRdM' : mktOf aM' = m')
    (hP1' : c'.accts kP1 = some aP1') (hIsP1' : IsPflAcct progId aP1')
    (hHdr1' : pflOf aP1' = p1'.hdr) (hLegs1' : ∀ j : Fin 8, legOf aP1' j.val = p1'.legs j)
    (hP2' : c'.accts kP2 = some aP2') (hIsP2' : IsPflAcct progId aP2')
    (hHdr2' : pflOf aP2' = p2'.hdr) (hLegs2' : ∀ j : Fin 8, legOf aP2' j.val = p2'.legs j)
    (hOth : ∀ k, k ≠ kDex → k ≠ kMkt → k ≠ kP1 → k ≠ kP2 → AcctUntouched c c' k) :
    AbsRel progId c' { w with
      dex := mapUpdate w.dex kDex d', markets := mapUpdate w.markets kMkt m'
      portfolios := mapUpdate (mapUpdate w.portfolios kP1 p1') kP2 p2' } := by
  have szD : AcctHasSize c c' kDex 136 := ⟨aD, aD', hD, hD', hDSz, dex_size_val ▸ hIsD'.2.1⟩
  have szM : AcctHasSize c c' kMkt 464 := ⟨aM, aM', hM, hM', hMSz, mkt_size_val ▸ hIsM'.2.1⟩
  have sz1 : AcctHasSize c c' kP1 976 := ⟨aP1, aP1', hP1, hP1', hP1Sz, pfl_size_val ▸ hIsP1'.2.1⟩
  have sz2 : AcctHasSize c c' kP2 976 := ⟨aP2, aP2', hP2, hP2', hP2Sz, pfl_size_val ▸ hIsP2'.2.1⟩
  refine ⟨by rw [hSlot, hR.slotEq], fun k d => ?_, fun k m => ?_, fun k p => ?_, fun k bal => ?_⟩
  · exact dex_upd hR hD' hIsD' hRdD' (fun h0 =>
      if h1 : k = kMkt then Or.inr ⟨464, by decide, h1 ▸ szM⟩
      else if h2 : k = kP1 then Or.inr ⟨976, by decide, h2 ▸ sz1⟩
      else if h3 : k = kP2 then Or.inr ⟨976, by decide, h3 ▸ sz2⟩
      else Or.inl (hOth k h0 h1 h2 h3)) d
  · exact mkt_upd hR hM' hIsM' hRdM' (fun h1 =>
      if h0 : k = kDex then Or.inr ⟨136, by decide, h0 ▸ szD⟩
      else if h2 : k = kP1 then Or.inr ⟨976, by decide, h2 ▸ sz1⟩
      else if h3 : k = kP2 then Or.inr ⟨976, by decide, h3 ▸ sz2⟩
      else Or.inl (hOth k h0 h1 h2 h3)) m
  · exact pfl2_upd hR hP1' hIsP1' hHdr1' hLegs1' hP2' hIsP2' hHdr2' hLegs2' (fun h2 h3 =>
      if h0 : k = kDex then Or.inr ⟨136, by decide, h0 ▸ szD⟩
      else if h1 : k = kMkt then Or.inr ⟨464, by decide, h1 ▸ szM⟩
      else Or.inl (hOth k h0 h1 h2 h3)) p
  · exact spl_rel_of_other hR
      (if h0 : k = kDex then Or.inr ⟨136, by decide, h0 ▸ szD⟩
       else if h1 : k = kMkt then Or.inr ⟨464, by decide, h1 ▸ szM⟩
       else if h2 : k = kP1 then Or.inr ⟨976, by decide, h2 ▸ sz1⟩
       else if h3 : k = kP2 then Or.inr ⟨976, by decide, h3 ▸ sz2⟩
       else Or.inl (hOth k h0 h1 h2 h3)) bal

/-! ## 4. `AbsRel` Bridge: Multi-Market Matcher Trade (Op 23) -/

private theorem ctx_excl {progId : Pubkey} {c c' : AccountDb} {kCtx : Pubkey} {aCtx : ChainAcct}
    {P : ChainAcct → Prop} (hCtx : c.accts kCtx = some aCtx) (hOwn : aCtx.owner ≠ progId)
    (hPost : ∀ a', c'.accts kCtx = some a' → a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET)
    (hPOwn : ∀ a, P a → a.owner = progId) (hPSz : ∀ a, P a → 4 ≤ a.data.size)
    (hPMag : ∀ a, P a → byteArrayReadU32 a.data 0 ≠ MAGIC_MRET) :
    (∃ x, c.accts kCtx = some x ∧ P x) ↔ (∃ x, c'.accts kCtx = some x ∧ P x) :=
  ⟨fun ⟨x, hx, hP⟩ => absurd (Option.some.inj (hCtx.symm.trans hx) ▸ hPOwn x hP) hOwn,
   fun ⟨x, hx, hP⟩ => (hPost x hx).elim
     (fun hLt => absurd (hPSz x hP) (Nat.not_le_of_gt hLt)) (fun hM => absurd hM (hPMag x hP))⟩

/-- `AbsRel` update bridge for `TradeWithMatcher` (Op 23): updates `Dex`, a list of `Market`s,
    two distinct `PortfolioState`s, and allows foreign matcher-context slot `kCtx` to change. -/
theorem absRel_tradeK_step {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld}
    {kDex kP1 kP2 kCtx : Pubkey} {mktUpds : List (Pubkey × Market)}
    {aD aP1 aP2 aCtx aD' aP1' aP2' : ChainAcct} {d' : Dex} {p1' p2' : PortfolioState}
    (hR : AbsRel progId c w) (hSlot : c'.slot = c.slot) (hNdM : (mktUpds.map Prod.fst).Nodup)
    (hD : c.accts kDex = some aD) (hDSz : aD.data.size = 136)
    (hP1 : c.accts kP1 = some aP1) (hP1Sz : aP1.data.size = 976)
    (hP2 : c.accts kP2 = some aP2) (hP2Sz : aP2.data.size = 976)
    (hCtx : c.accts kCtx = some aCtx) (hCtxOwn : aCtx.owner ≠ progId)
    (hCtxPost : ∀ a', c'.accts kCtx = some a' → a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET)
    (hMkts : ∀ kv ∈ mktUpds, ∃ aM aM', c.accts kv.1 = some aM ∧ aM.data.size = 464 ∧
      c'.accts kv.1 = some aM' ∧ IsMktAcct progId aM' ∧ mktOf aM' = kv.2)
    (hD' : c'.accts kDex = some aD') (hIsD' : IsDexAcct progId aD') (hRdD' : dexOf aD' = d')
    (hP1' : c'.accts kP1 = some aP1') (hIsP1' : IsPflAcct progId aP1')
    (hHdr1' : pflOf aP1' = p1'.hdr) (hLegs1' : ∀ j : Fin 8, legOf aP1' j.val = p1'.legs j)
    (hP2' : c'.accts kP2 = some aP2') (hIsP2' : IsPflAcct progId aP2')
    (hHdr2' : pflOf aP2' = p2'.hdr) (hLegs2' : ∀ j : Fin 8, legOf aP2' j.val = p2'.legs j)
    (hOth : ∀ k, k ≠ kDex → k ≠ kP1 → k ≠ kP2 → k ≠ kCtx →
      (∀ kv ∈ mktUpds, kv.1 ≠ k) → AcctUntouched c c' k) :
    AbsRel progId c' { w with
      dex := mapUpdate w.dex kDex d', markets := mapUpdateList w.markets mktUpds
      portfolios := mapUpdate (mapUpdate w.portfolios kP1 p1') kP2 p2'
      splBalances := fun k =>
        if k = kCtx then (abstractOf progId c').splBalances kCtx else w.splBalances k } := by
  have szD : AcctHasSize c c' kDex 136 := ⟨aD, aD', hD, hD', hDSz, dex_size_val ▸ hIsD'.2.1⟩
  have sz1 : AcctHasSize c c' kP1 976 := ⟨aP1, aP1', hP1, hP1', hP1Sz, pfl_size_val ▸ hIsP1'.2.1⟩
  have sz2 : AcctHasSize c c' kP2 976 := ⟨aP2, aP2', hP2, hP2', hP2Sz, pfl_size_val ▸ hIsP2'.2.1⟩
  have szM {kv} (hm : kv ∈ mktUpds) : AcctHasSize c c' kv.1 464 := by
    obtain ⟨aM, aM', h1, h2, h3, h4, _⟩ := hMkts kv hm
    exact ⟨aM, aM', h1, h3, h2, mkt_size_val ▸ h4.2.1⟩
  have hMCase (k : Pubkey) (hM : ∃ kv ∈ mktUpds, kv.1 = k) : AcctHasSize c c' k 464 :=
    hM.elim fun _ ⟨hm, eq⟩ => eq ▸ szM hm
  refine ⟨by rw [hSlot, hR.slotEq], fun k d => ?_, fun k m => ?_, fun k p => ?_, fun k bal => ?_⟩
  · dsimp only
    by_cases h0 : k = kDex
    · subst h0
      rw [mapUpdate_self]
      exact acct_updated_at hD' hIsD' hRdD' d
    · rw [mapUpdate_ne _ _ h0]
      by_cases hC : k = kCtx
      · subst hC
        exact (hR.dexRel k d).trans (ctx_excl hCtx hCtxOwn hCtxPost (fun _ h => h.1.1)
          (fun _ h => Nat.le_of_lt ((h.1.2.1.trans dex_size_val).symm ▸ (by decide : 4 < 136)))
          (fun _ h hm => absurd (hm.symm.trans h.1.2.2) (by decide)))
      · exact dex_rel_of_other hR (if h1 : k = kP1 then Or.inr ⟨976, by decide, h1 ▸ sz1⟩
          else if h2 : k = kP2 then Or.inr ⟨976, by decide, h2 ▸ sz2⟩
          else if hM : ∃ kv ∈ mktUpds, kv.1 = k then Or.inr ⟨464, by decide, hMCase k hM⟩
          else Or.inl (hOth k h0 h1 h2 hC fun kv hm eq => hM ⟨kv, hm, eq⟩)) d
  · dsimp only
    by_cases hM : ∃ kv ∈ mktUpds, kv.1 = k
    · obtain ⟨⟨km, mv⟩, hMem, rfl⟩ := hM
      rw [mapUpdateList_mem w.markets hNdM hMem]
      obtain ⟨_, aM', _, _, hLk', hIsM', hRdM'⟩ := hMkts (km, mv) hMem
      exact acct_updated_at hLk' hIsM' hRdM' m
    · rw [mapUpdateList_of_not_mem w.markets mktUpds fun kv hm eq => hM ⟨kv, hm, eq⟩]
      by_cases hC : k = kCtx
      · subst hC
        exact (hR.mktRel k m).trans (ctx_excl hCtx hCtxOwn hCtxPost (fun _ h => h.1.1)
          (fun _ h => Nat.le_of_lt ((h.1.2.1.trans mkt_size_val).symm ▸ (by decide : 4 < 464)))
          (fun _ h hm => absurd (hm.symm.trans h.1.2.2) (by decide)))
      · exact mkt_rel_of_other hR (if h0 : k = kDex then Or.inr ⟨136, by decide, h0 ▸ szD⟩
          else if h1 : k = kP1 then Or.inr ⟨976, by decide, h1 ▸ sz1⟩
          else if h2 : k = kP2 then Or.inr ⟨976, by decide, h2 ▸ sz2⟩
          else Or.inl (hOth k h0 h1 h2 hC fun kv hm eq => hM ⟨kv, hm, eq⟩)) m
  · dsimp only
    by_cases h2 : k = kP2
    · subst h2
      rw [mapUpdate_self]
      exact pfl_updated_at hP2' hIsP2' hHdr2' hLegs2' p
    · rw [mapUpdate_ne _ _ h2]
      by_cases h1 : k = kP1
      · subst h1
        rw [mapUpdate_self]
        exact pfl_updated_at hP1' hIsP1' hHdr1' hLegs1' p
      · rw [mapUpdate_ne _ _ h1]
        by_cases hC : k = kCtx
        · subst hC
          exact (hR.pflRel k p).trans (ctx_excl hCtx hCtxOwn hCtxPost (fun _ h => h.1.1)
            (fun _ h => Nat.le_of_lt ((h.1.2.1.trans pfl_size_val).symm ▸ (by decide : 4 < 976)))
            (fun _ h hm => absurd (hm.symm.trans h.1.2.2) (by decide)))
        · exact pfl_rel_of_other hR (if h0 : k = kDex then Or.inr ⟨136, by decide, h0 ▸ szD⟩
            else if hM : ∃ kv ∈ mktUpds, kv.1 = k then Or.inr ⟨464, by decide, hMCase k hM⟩
            else Or.inl (hOth k h0 h1 h2 hC fun kv hm eq => hM ⟨kv, hm, eq⟩)) p
  · dsimp only
    by_cases hC : k = kCtx
    · subst hC
      simp only [↓reduceIte]
      exact (absRel_abstractOf progId c').splRel k bal
    · simp only [hC, ↓reduceIte]
      exact spl_rel_of_other hR (if h0 : k = kDex then Or.inr ⟨136, by decide, h0 ▸ szD⟩
        else if h1 : k = kP1 then Or.inr ⟨976, by decide, h1 ▸ sz1⟩
        else if h2 : k = kP2 then Or.inr ⟨976, by decide, h2 ▸ sz2⟩
        else if hM : ∃ kv ∈ mktUpds, kv.1 = k then Or.inr ⟨464, by decide, hMCase k hM⟩
        else Or.inl (hOth k h0 h1 h2 hC fun kv hm eq => hM ⟨kv, hm, eq⟩)) bal

end Percolator.Verify.AbstractCoreTradeBridge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreTradeBridge."
