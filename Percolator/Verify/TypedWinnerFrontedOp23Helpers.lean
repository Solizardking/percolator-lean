import Percolator.Verify.TypedOp23LpGrowTwoTxLink
import Percolator.Verify.TypedVaultLpOracleAmmFront
import LeanSVM.Verify.TxCommitFrame
import LeanSVM.Verify.TypedArrayAuto
import LeanSVM.Verify.Hygiene

/-!
Support definitions and `TxCommitFrame` / `TypedArrayAuto` helpers for lifting compiled Op 23
(`handleTradeWithMatcher` + `OracleAmmMatcher.entrypoint` CPI) onto `Chain` (`commitTx`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedWinnerFrontedOp23Helpers

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.ChainLiveness LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.TypedArrayAuto
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedTradeWire3 (QuadWall)

/-- Canonical 8-account meta list for single-market Op 23 against `OracleAmmMatcher`:
    `[dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx, mkt, feed]`. -/
def op23AmmMetas (dexKey pflWKey ownerWKey lpPflKey matcherProgKey matcherCtxKey mktKey feedKey : Pubkey) :
    List TxAccMeta :=
  [⟨dexKey, true⟩, ⟨pflWKey, true⟩, ⟨ownerWKey, false⟩, ⟨lpPflKey, true⟩,
   ⟨matcherProgKey, false⟩, ⟨matcherCtxKey, true⟩, ⟨mktKey, true⟩, ⟨feedKey, false⟩]

/-- Dirty slots written by Op 23 (`dex`, `takerPfl`, `lpPfl`, `matcherCtx`, `mkt`). -/
def op23Dirty : List (Fin 8) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]

theorem op23_writable {c : Chain}
    {dexKey pflWKey ownerWKey lpPflKey matcherProgKey matcherCtxKey mktKey feedKey : Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c (op23AmmMetas dexKey pflWKey ownerWKey lpPflKey matcherProgKey
      matcherCtxKey mktKey feedKey) [ownerWKey] ix pid 8)
    (hNd : ∀ i : Fin 8, b.nonDup i = true) :
    ∀ j ∈ op23Dirty, WritableSlot b j := by
  intro j hj
  refine ⟨hNd j, ?_⟩
  simp only [op23Dirty, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl
  all_goals exact metaIsWritable_of_getElem _ _ rfl

theorem op23_absent {c : Chain}
    {dexKey pflWKey ownerWKey lpPflKey matcherProgKey matcherCtxKey mktKey feedKey : Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c (op23AmmMetas dexKey pflWKey ownerWKey lpPflKey matcherProgKey
      matcherCtxKey mktKey feedKey) [ownerWKey] ix pid 8) :
    CoversAbsentWritable b op23Dirty := by
  intro key hClean _
  simp only [dirtyKeys, op23Dirty, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hClean
  obtain ⟨h0, h1, h3, h5, h6⟩ := hClean
  have e0 : dexKey ≠ key := Ne.symm h0
  have e1 : pflWKey ≠ key := Ne.symm h1
  have e3 : lpPflKey ≠ key := Ne.symm h3
  have e5 : matcherCtxKey ≠ key := Ne.symm h5
  have e6 : mktKey ≠ key := Ne.symm h6
  simp only [metaIsWritable, op23AmmMetas, List.any_cons, List.any_nil, Bool.or_false,
    Bool.and_false, Bool.and_true, beq_eq_false_iff_ne.mpr e0, beq_eq_false_iff_ne.mpr e1,
    beq_eq_false_iff_ne.mpr e3, beq_eq_false_iff_ne.mpr e5, beq_eq_false_iff_ne.mpr e6]

theorem quadWall_sub_dirty {c : Chain}
    {dexKey pflWKey ownerWKey lpPflKey matcherProgKey matcherCtxKey mktKey feedKey : Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c (op23AmmMetas dexKey pflWKey ownerWKey lpPflKey matcherProgKey
      matcherCtxKey mktKey feedKey) [ownerWKey] ix pid 8)
    (hNd : ∀ i : Fin 8, b.nonDup i = true)
    (hSz0 : Dex.size.toNat ≤ (b.acct ⟨0, by decide⟩).data.size)
    (hSz1 : portfolioLayout.totalSize.toNat ≤ (b.acct ⟨1, by decide⟩).data.size)
    (hSz3 : portfolioLayout.totalSize.toNat ≤ (b.acct ⟨3, by decide⟩).data.size)
    (hSz6 : Market.size.toNat ≤ (b.acct ⟨6, by decide⟩).data.size)
    {x : Ptr} (hx : QuadWall (b.dataPtr 0) (b.dataPtr 6) (b.dataPtr 1) (b.dataPtr 3) x) :
    dirtyData b op23Dirty x := by
  have add0 (p : Ptr) : p + 0 = p := u64_add_0 p
  rcases hx with hD | hM | hL | hS
  · exact in_dirtyData (i := ⟨0, by decide⟩) (by simp [op23Dirty]) (hNd _) (off := 0) (size := Dex.size)
      (by simpa using hSz0) (by simpa [add0] using hD)
  · exact in_dirtyData (i := ⟨6, by decide⟩) (by simp [op23Dirty]) (hNd _) (off := 0) (size := Market.size)
      (by simpa using hSz6) (by simpa [add0] using hM)
  · exact in_dirtyData (i := ⟨1, by decide⟩) (by simp [op23Dirty]) (hNd _) (off := 0) (size := PflOff.size)
      (by simpa [show PflOff.size.toNat = portfolioLayout.totalSize.toNat from rfl] using hSz1)
      (by simpa [add0] using hL)
  · exact in_dirtyData (i := ⟨3, by decide⟩) (by simp [op23Dirty]) (hNd _) (off := 0) (size := PflOff.size)
      (by simpa [show PflOff.size.toNat = portfolioLayout.totalSize.toNat from rfl] using hSz3)
      (by simpa [add0] using hS)

theorem leg_readback_eq {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    {b : TxSlotBundle c metas signers ix pid n} {sPost : SvmState} {i : Fin n}
    (rb : SlotReadback b sPost i) (hSz : portfolioLayout.totalSize.toNat ≤ (b.acct i).data.size)
    {j : Nat} (hj : j < 8) :
    portfolioLayout.readSlotBytes
      ((commitTx c metas signers sPost).acctOrEmpty (b.key i)).data j =
      Leg.read sPost (legPtrAt (b.dataPtr i.val) (UInt64.ofNat j)) := by
  have h := (StructArrayLens.slotReadback_codec (L := legLayout) portfolioLayout.elem
    rb hSz (by decide) hj).symm
  have h2 : legLayout.elemPtr (b.dataPtr i.val) j =
      legPtrAt (b.dataPtr i.val) (UInt64.ofNat j) := by
    rw [ArrayLayout.elemPtr_eq_slotAddr]
    rfl
  rw [h2] at h
  exact h

theorem leg_read_pre_of_mcFrame {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPre sCore : SvmState}
    (b : TxSlotBundle c metas signers ix pid 8) (hNd : ∀ i : Fin 8, b.nonDup i = true)
    (hPre : sPre.mem = b.sPre.mem) (hSz1 : (b.acct ⟨1, by decide⟩).data.size = 976)
    (hMc : MemStackOr sPre sCore (dirtyData b [⟨5, by decide⟩])) {j : Nat} (hj : j < 8) :
    Leg.read sCore (legPtrAt (b.dataPtr 1) (UInt64.ofNat j)) =
      Leg.read b.sPre (legPtrAt (b.dataPtr 1) (UInt64.ofNat j)) := by
  have hDisj := slotDisjoint (b := b) (i := ⟨1, by decide⟩) (j := ⟨5, by decide⟩)
    (by decide) (hNd _) (hNd _)
  have hSpan1 : SpanValid (b.dataPtr 1) (UInt64.ofNat 976) := by
    have h := (b.slot_spanValid (hNd ⟨1, by decide⟩)).1
    rwa [hSz1] at h
  have hJ : (UInt64.ofNat j).toNat = j :=
    UInt64.toNat_ofNat_of_lt (Nat.lt_trans hj (by decide))
  have hMul : (UInt64.ofNat j * Leg.size).toNat = j * 104 := by
    have hLg : Leg.size.toNat = 104 := rfl
    rw [UInt64.toNat_mul, hJ, hLg]
    exact Nat.mod_eq_of_lt (by omega)
  have hEnd : (b.dataPtr 1).toNat + 976 < 2 ^ 64 := hSpan1.2
  have hLegBase : (legPtrAt (b.dataPtr 1) (UInt64.ofNat j)).toNat =
      (b.dataPtr 1).toNat + 144 + j * 104 := by
    unfold legPtrAt slotAddr
    have hHdr : PortfolioHeader.size.toNat = 144 := rfl
    have hA : (b.dataPtr 1 + PortfolioHeader.size).toNat = (b.dataPtr 1).toNat + 144 :=
      u64_add_toNat_noWrap (by omega)
    have hSum : (b.dataPtr 1 + PortfolioHeader.size).toNat +
        (UInt64.ofNat j * Leg.size).toNat < 2 ^ 64 := by
      rw [hA, hMul]
      omega
    rw [u64_add_toNat_noWrap hSum, hA, hMul]
  have hSpanLo := hSpan1.1
  have hLgSz : portfolioLayout.elem.size.toNat = 104 := rfl
  refine portfolioLayout.elem.read_local ⟨by omega, by omega⟩ (fun x hx => ?_)
  refine ((hMc x ?_).trans (congrFun hPre x)).symm
  intro hBad
  rcases hBad with hStk | ⟨k, hk, _, hIn⟩
  · have := hSpan1.1
    unfold inSpan at hx
    omega
  · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
    have hk' : k = ⟨5, by decide⟩ := Fin.ext hk
    subst hk'
    unfold inSpan at hx
    unfold inSpanNat at hIn
    have hOff88 : ABI.accDataOffset.toNat = 88 := rfl
    have hI1 := (b.slot_info (hNd ⟨1, by decide⟩)).2.1
    have hI5 := (b.slot_info (hNd ⟨5, by decide⟩)).2.1
    dsimp only at hI1 hI5 hDisj hIn
    have hDp1 : (b.dataPtr 1).toNat = (b.slotPtr 1).toNat + 88 :=
      u64_add_toNat_noWrap (by omega)
    have hDp5 : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 :=
      u64_add_toNat_noWrap (by omega)
    unfold SlotDisjoint at hDisj
    dsimp only at hDisj
    rw [hSz1] at hDisj
    omega

theorem meta_own_sz {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas signers ix pid n}
    {dirty : List (Fin n)} {sPost : SvmState} (hDf : DataFrame b dirty sPost)
    {k : Pubkey} {a0 a1 : ChainAcct}
    (h0 : c.accts k = some a0) (h1 : (commitTx c metas signers sPost).accts k = some a1) :
    a1.owner = a0.owner ∧ a1.data.size = a0.data.size := by
  have hm := hDf.metadata_unchanged k
  simp only [Chain.acctOrEmpty, h0, h1] at hm
  exact ⟨hm.1, hm.2.2⟩

/-- Preserves `ChainDataBounded` across a 3-account update keeping data sizes fixed. -/
theorem cdb_update3_local {c c' : Chain} {k0 k1 k2 : Pubkey} {a0 a1 a2 a0' a1' a2' : ChainAcct}
    (hc : ChainDataBounded c)
    (h0 : c.accts k0 = some a0) (h1 : c.accts k1 = some a1) (h2 : c.accts k2 = some a2)
    (h0' : c'.accts k0 = some a0') (h1' : c'.accts k1 = some a1') (h2' : c'.accts k2 = some a2')
    (s0 : a0'.data.size = a0.data.size) (s1 : a1'.data.size = a1.data.size)
    (s2 : a2'.data.size = a2.data.size)
    (hFr : ∀ k, k ≠ k0 → k ≠ k1 → k ≠ k2 → c'.accts k = c.accts k) :
    ChainDataBounded c' := by
  intro k a ha
  by_cases e0 : k = k0
  · subst e0
    cases h0'.symm.trans ha
    exact s0.symm ▸ hc k a0 h0
  · by_cases e1 : k = k1
    · subst e1
      cases h1'.symm.trans ha
      exact s1.symm ▸ hc k a1 h1
    · by_cases e2 : k = k2
      · subst e2
        cases h2'.symm.trans ha
        exact s2.symm ▸ hc k a2 h2
      · exact hc k a ((hFr k e0 e1 e2).symm.trans ha)

#print axioms op23_writable
#print axioms quadWall_sub_dirty
#print axioms leg_read_pre_of_mcFrame
#print axioms cdb_update3_local

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerFrontedOp23Helpers."

end Percolator.Verify.TypedWinnerFrontedOp23Helpers
