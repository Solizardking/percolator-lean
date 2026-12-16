import Percolator.Verify.AbstractResolveDebtSimpleB
import LeanSVM.Verify.Hygiene

/-!
# Simple Ops Part C: `createMarket` & `updateOracle` (Issue #158)

Proves `DebtChainInv` preservation with zero debt increment for `createMarket`
(using `AbstractCoreExactRules.handleCreateMarket_birth_rules`) and `updateOracle`
(directly reusing `AbstractResolveFrontedDebt.compiled_updateOracle_preserves_debt`).
-/

namespace Percolator.Verify.AbstractResolveDebtSimpleC

open LeanSVM LeanSVM.Verify Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt AbstractResolveDebtBase
open AbstractResolveDebtLegOps AbstractResolveDebtVault AbstractResolveDebtSimpleA AbstractResolveDebtSimpleB
open AbstractMarketSumsTransport AbstractSimpleSpecs AgaveAuto TxCommitFrame TypedSimpleWire Classical

variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {t : SvmState} {pKeys : List Pubkey} {U : Pubkey → Nat}

theorem dirty01 {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
    {i j : Fin n} {a1 a2 : ChainAcct} {sz1 sz2 : UInt64}
    (ni : b.nonDup i = true) (nj : b.nonDup j = true)
    (h1 : c.accts (b.key i) = some a1) (h2 : c.accts (b.key j) = some a2)
    (s1 : a1.data.size = sz1.toNat) (s2 : a2.data.size = sz2.toNat) :
    ∀ x, (inSpan (b.dataPtr i.val) sz1 x ∨ inSpan (b.dataPtr j.val) sz2 x) →
      b.inDirtyDataSlots [i.val, j.val] x := by
  intro x hx
  rcases hx with h | h
  · obtain ⟨k, hm, hnd, hs⟩ := AbstractMarketSumsTransport.span_dirty b i ni h1 s1 x h
    exact ⟨k, List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hm)), hnd, hs⟩
  · obtain ⟨k, hm, hnd, hs⟩ := AbstractMarketSumsTransport.span_dirty b j nj h2 s2 x h
    exact ⟨k, List.mem_cons_of_mem _ (List.mem_singleton.mpr (List.mem_singleton.mp hm)), hnd, hs⟩

private theorem progMarketLegs_empty_of_uninit {pid mk : Pubkey} {m : ChainAcct}
    (inv : DebtChainInv pid c pKeys U) (hm : c.accts mk = some m)
    (hUninit : byteArrayReadU32 m.data 0 = 0) :
    progMarketLegs pid mk c pKeys = [] := by
  unfold progMarketLegs
  rw [List.flatMap_eq_nil_iff]
  intro pk _
  cases hp : c.accts pk with
  | none => rfl
  | some p =>
    by_cases hP : IsPflAcct pid p
    · simp only [hP, ↓reduceIte, pflLegsFor]
      rw [List.filter_eq_nil_iff]
      intro l hl
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, not_and]
      intro hAct hMk
      obtain ⟨m', hm', hLive⟩ := (inv.2.2.1 pk p hp hP j (List.mem_range.mp hj)).2.2 hAct
      rw [hMk] at hm'
      cases Option.some.inj (hm.symm.trans hm')
      rcases hLive with hM | hR
      · exact (by decide : (0 : UInt32) ≠ MAGIC_MARKET) (hUninit.symm.trans hM.2.2)
      · exact (by decide : (0 : UInt32) ≠ MAGIC_CLOSED) (hUninit.symm.trans hR.2.2)
    · simp [hP]

private theorem birth_mktDebtOk {s : SvmState} {ix : LeanSVM.ByteSlice} {m : Market} {u : Nat}
    (hB : AbstractCoreExactRules.BirthRules s ix m) : MktDebtOk m [] u := by
  unfold AbstractCoreExactRules.BirthRules at hB
  rcases hB with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hSt, _, _, _, _, hOiL, hOiS, hRL, hRS, hTot, _, hFr, _, _⟩
  refine ⟨?_, Or.inr hFr, fun hs => absurd (hSt.symm.trans hs) (by decide),
    fun _ => hOiL.trans hOiS.symm, by simp [hOiL, hRL], by simp [hOiS, hRS],
    by simp [hRL, sideRaw, PureChainInvariants.sumBy], by simp [hRS, sideRaw, PureChainInvariants.sumBy]⟩
  unfold FrontedDebtInv unrealLong unrealShort sideUnreal
  rw [hTot, hFr]
  have hD : (0 : Int) ≤ D := by decide
  have hPos : (0 : Int) ≤ (m.realizedPool.toNat : Int) + (u : Int) := by omega
  have hMul := Int.mul_nonneg hPos hD
  simp only [UInt64.toNat_zero, Int.natCast_zero, Int.add_zero, Int.zero_mul, List.filter_nil,
    List.map_nil, List.sum_nil]
  omega

/-- `createMarket` preserves `DebtChainInv` with zero debt. -/
theorem debtCreateMarket_pres (inv : DebtChainInv w.progId c pKeys U)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.SimpleOps.handleCreateMarket ACC_MEM_LO
      (serializeTx c metas signers ix w.progId) = .ok () t) :
    DebtChainInv w.progId (commitTx c metas signers t) pKeys U := by
  obtain ⟨b, d, m, hd, hm, dl, sm, hUninit, wi, wj, mem, _, _, vm, _⟩ := createMarket_effect bounds run
  obtain ⟨_, _, _, _, _, _, parse, birth⟩ := AbstractCoreExactRules.handleCreateMarket_birth_rules _ _ _
    (show 400 ≤ STACK_MEM_HI.toNat by decide) (Nat.le_refl _) run
  obtain ⟨_, b', rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.CreateMarketAccs.unpack_sound bounds parse
  have hB := birth vm
  have frame := mem.weaken (dirty01 b.tx (i := 0) (j := 1) (b.allNonDup 0) (b.allNonDup 1) hd hm dl.2.1 sm)
  have fr := AbstractMarketSumsTransport.avoid_frame bounds frame
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0, 1])
      (dirty := fun k => k = b.dexKey ∨ k = b.mktKey) fun i hi => by
        rcases List.mem_cons.mp hi with e | e
        · exact Or.inl (congrArg b.tx.key (Fin.ext e))
        · exact Or.inr (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp e))))
  have rd := (readback_of_header (b := b.tx) (i := 0) ⟨b.allNonDup 0, wi⟩
    (b.tx.hdr_unchanged_of_inDirtyDataSlots frame (b.allNonDup 0))).1
  have oldD : b.tx.acct 0 = d := AgaveAuto.acctOrEmpty_eq_of_lookup hd
  have hSzD : ((commitTx c metas signers t).acctOrEmpty b.dexKey).data.size = Dex.size.toNat :=
    rd.data_size_eq.trans (oldD ▸ dl.2.1)
  obtain ⟨aM, haM, hOwnM, hSzM, _, hReadM⟩ := Market.readBytes_commitTx b.tx rfl frame (b.allNonDup 1) hm
    (sm ▸ Nat.le_refl _) wj
  have hNP_D : ¬ IsPflAcct w.progId ((commitTx c metas signers t).acctOrEmpty b.dexKey) := fun h =>
    (by decide : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat) (hSzD.symm.trans h.2.1)
  have hNP_D0 : ¬ IsPflAcct w.progId d := fun h =>
    (by decide : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat) (dl.2.1.symm.trans h.2.1)
  have hNP_M : ¬ IsPflAcct w.progId aM := fun h =>
    (by decide : Market.size.toNat ≠ portfolioLayout.totalSize.toNat) ((hSzM.trans sm).symm.trans h.2.1)
  have hNP_M0 : ¬ IsPflAcct w.progId m := fun h =>
    (by decide : Market.size.toNat ≠ portfolioLayout.totalSize.toNat) (sm.symm.trans h.2.1)
  have hRdLook : (commitTx c metas signers t).accts b.dexKey =
      some ((commitTx c metas signers t).acctOrEmpty b.dexKey) := rd.lookup
  have hMLook : (commitTx c metas signers t).accts b.mktKey = some aM := haM
  have hLegs : ∀ mk, progMarketLegs w.progId mk (commitTx c metas signers t) pKeys =
      progMarketLegs w.progId mk c pKeys := fun mk =>
    progMarketLegs_eq_of_creditFrame fr fun q hq => by
      rcases hq with rfl | rfl
      · rw [hRdLook, hd]
        simp only [ite_eq_right hNP_D, ite_eq_right hNP_D0]
      · rw [hMLook, hm]
        simp only [ite_eq_right hNP_M, ite_eq_right hNP_M0]
  refine debtChainInv_of_creditFrame inv fr inv.1 (fun _ h => h) ?_ ?_ ?_ ?_
  · intro k a' hD ha' hP
    rcases hD with rfl | rfl
    · cases Option.some.inj (rd.lookup.symm.trans ha')
      exact (hNP_D hP).elim
    · cases Option.some.inj (haM.symm.trans ha')
      exact (hNP_M hP).elim
  · intro k a' hD ha' hM
    rcases hD with rfl | rfl
    · cases Option.some.inj (rd.lookup.symm.trans ha')
      exact ((by decide : Dex.size.toNat ≠ Market.size.toNat) (hSzD.symm.trans hM.2.1)).elim
    · cases Option.some.inj (haM.symm.trans ha')
      rw [hLegs b.mktKey, progMarketLegs_empty_of_uninit inv hm hUninit]
      have hRead : mktOf aM = Market.read t b.mktData := hReadM
      rw [hRead]
      exact birth_mktDebtOk hB
  · intro k m0 hD hm0 hL
    rcases hD with rfl | rfl
    · cases Option.some.inj (hd.symm.trans hm0)
      rcases hL with hM | hR
      · exact ((by decide : Dex.size.toNat ≠ Market.size.toNat) (dl.2.1.symm.trans hM.2.1)).elim
      · exact ((by decide : MAGIC_DEX ≠ MAGIC_CLOSED) (dl.2.2.symm.trans hR.2.2)).elim
    · cases Option.some.inj (hm.symm.trans hm0)
      rcases hL with hM | hR
      · exact ((by decide : (0 : UInt32) ≠ MAGIC_MARKET) (hUninit.symm.trans hM.2.2)).elim
      · exact ((by decide : (0 : UInt32) ≠ MAGIC_CLOSED) (hUninit.symm.trans hR.2.2)).elim
  · intro k a' _ ha' hM
    rw [hLegs k]
    exact inv.2.2.2 k a' ha' hM

/-- `updateOracle` preserves `DebtChainInv` with zero debt. -/
theorem debtUpdateOracle_pres (inv : DebtChainInv w.progId c pKeys U)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.SimpleOps.handleUpdateOracle ACC_MEM_LO
      (serializeTx c metas signers ix w.progId) = .ok () t) :
    DebtChainInv w.progId (commitTx c metas signers t) pKeys U := by
  obtain ⟨b, a0, ha0, _, _, hActPre0, _⟩ := (oracle_effect bounds run).1
  obtain ⟨hOwn0, sz, hMag0, wr, hv, mem⟩ := (oracle_effect bounds run).2 b a0 ha0
  have old : b.tx.acct 0 = a0 := AgaveAuto.acctOrEmpty_eq_of_lookup ha0
  have rules := TypedSimpleWire.oracleRules b hv run
  have eqPost := rules.2.2.2.2.2.2.2.2.2.2
  have frame := mem.weaken (AbstractMarketSumsTransport.span_dirty b.tx 0 (b.allNonDup 0) ha0 sz)
  have fr := AbstractMarketSumsTransport.avoid_frame bounds frame
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0]) (dirty := (· = b.mktKey)) fun i hi =>
      congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))
  obtain ⟨a2, ha2, hOwn2, hSz2, _, read⟩ := Market.readBytes_commitTx b.tx rfl frame
    (b.allNonDup 0) ha0 (sz ▸ Nat.le_refl _) wr
  have pre := Market.readBytes_eq_read_pre b.tx (b.allNonDup 0)
    (by simpa only [old, sz] using Nat.le_refl Market.size.toNat)
  have hP : mktOf a0 = Market.read b.tx.sPre b.mktData := (congrArg mktOf old.symm).trans pre
  have hR : mktOf a2 = Market.read t b.mktData := read
  have hNP0 : ¬ IsPflAcct w.progId a0 := fun h =>
    (by decide : Market.size.toNat ≠ portfolioLayout.totalSize.toNat) (sz.symm.trans h.2.1)
  have hNP2 : ¬ IsPflAcct w.progId a2 := fun h =>
    (by decide : Market.size.toNat ≠ portfolioLayout.totalSize.toNat) ((hSz2.trans sz).symm.trans h.2.1)
  have ha2' : (commitTx c metas signers t).accts b.mktKey = some a2 := ha2
  have hLegs : ∀ mk, progMarketLegs w.progId mk (commitTx c metas signers t) pKeys =
      progMarketLegs w.progId mk c pKeys := fun mk =>
    progMarketLegs_eq_of_creditFrame fr fun q hq => by
      subst hq
      rw [ha2', ha0]
      simp only [ite_eq_right hNP2, ite_eq_right hNP0]
  obtain ⟨acct, auth, ixS, prog, hParse, hDebtStep⟩ := compiled_updateOracle_preserves_debt
    (legs := progMarketLegs w.progId b.mktKey c pKeys) (U := U b.mktKey)
    (show 400 ≤ STACK_MEM_HI.toNat by decide) (Nat.le_refl _) (show STACK_MEM_HI - 40 ≠ 0 by decide) run
  obtain ⟨_, b', hAcctEq, _, hIxEq, _⟩ := Lifecycle.UpdateOracleAccs.unpack_sound bounds hParse
  have hDataEq : acct.dataPtr = b.mktData := by
    rw [hAcctEq]
    rfl
  have hIxValid : SpanValid ixS.ptr ixS.len := by
    rw [hIxEq]
    exact b.tx.ixSpanValid
  refine debtChainInv_of_creditFrame inv fr inv.1 (fun _ h => h) ?_ ?_ ?_ ?_
  · intro k a' hk ha' hP
    subst hk
    cases Option.some.inj (ha2.symm.trans ha')
    exact (hNP2 hP).elim
  · intro k a' hk ha' hM
    subst hk
    cases Option.some.inj (ha2.symm.trans ha')
    rw [hLegs b.mktKey]
    have ok0 := inv.2.2.2 b.mktKey a0 ha0 ⟨hOwn0, sz, hMag0⟩
    rw [hP] at ok0
    have hActPre : (Market.read b.tx.sPre b.mktData).status = STATUS_ACTIVE :=
      (congrArg Market.status hP).symm.trans hActPre0
    have hDebt := hDebtStep (hDataEq ▸ hv) hIxValid (hDataEq ▸ ok0.2.2.2.1 hActPre)
      (hDataEq ▸ ok0.2.2.2.2.1) (hDataEq ▸ ok0.2.2.2.2.2.1) (hDataEq ▸ ok0.2.2.2.2.2.2.1)
      (hDataEq ▸ ok0.2.2.2.2.2.2.2) (hDataEq ▸ ok0.1)
    rw [hDataEq] at hDebt
    rw [hR]
    have hF := congrArg (fun m => (m.realizedPool, m.insFronted, m.status, m.oiLong, m.oiShort,
      m.rawBasisLong, m.rawBasisShort)) eqPost
    simp only [Prod.mk.injEq] at hF
    obtain ⟨hRP, hIF, hSt, hOL, hOS, hRL, hRS⟩ := hF
    refine ⟨hDebt, by simpa only [PotMutex, hRP, hIF] using ok0.2.1,
      fun hs => absurd (hSt.trans hActPre |>.symm.trans hs) (by decide),
      fun _ => hOL.trans ((ok0.2.2.2.1 hActPre).trans hOS.symm), ?_, ?_, ?_, ?_⟩
    · rw [hOL, hRL]
      exact ok0.2.2.2.2.1
    · rw [hOS, hRS]
      exact ok0.2.2.2.2.2.1
    · rw [hRL]
      exact ok0.2.2.2.2.2.2.1
    · rw [hRS]
      exact ok0.2.2.2.2.2.2.2
  · intro k m0 hk hm0 hL
    subst hk
    cases Option.some.inj (ha0.symm.trans hm0)
    have hMag2 : (mktOf a2).magic = MAGIC_MARKET :=
      (congrArg Market.magic hR).trans ((congrArg Market.magic eqPost).trans
        ((congrArg Market.magic hP).symm.trans hMag0))
    exact ⟨a2, ha2, Or.inl ⟨hOwn2.trans hOwn0, hSz2.trans sz, hMag2⟩⟩
  · intro k a' _ ha' hM
    rw [hLegs k]
    exact inv.2.2.2 k a' ha' hM

#print axioms debtCreateMarket_pres
#print axioms debtUpdateOracle_pres

end Percolator.Verify.AbstractResolveDebtSimpleC

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtSimpleC."
