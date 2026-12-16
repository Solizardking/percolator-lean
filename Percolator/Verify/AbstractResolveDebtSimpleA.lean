import Percolator.Verify.AbstractResolveDebtVault
import Percolator.Verify.AbstractOiLeRawKernels
import LeanSVM.Verify.Hygiene

/-!
# Simple Ops Part A: `initDex`, `startWindDown`, `initPortfolio`, `setPortfolioMatcher`, `closeAccount` (Issue #158)

Proves `DebtChainInv` preservation with zero debt increment for these 5 simple lifecycle
handlers, plus a shared `CreditFrame`-based helper `debtChainInv_of_creditFrame`.
-/

namespace Percolator.Verify.AbstractResolveDebtSimpleA

open LeanSVM LeanSVM.Verify Percolator Percolator.TypedAccounts
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt AbstractResolveDebtBase
open AbstractResolveDebtLegOps AbstractResolveDebtVault AbstractMarketSumsTransport
open AbstractSimpleSpecs AbstractVaultSpecs AgaveAuto TxCommitFrame TypedSimpleWire Classical

variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost t : SvmState} {hCpi : VerifyCpiHandler} {pKeys : List Pubkey} {U : Pubkey → Nat}

/-- General transport of `DebtChainInv` across a `CreditFrame c post D` where `pKeys'` is a
    duplicate-free superset of `pKeys` (identical unless `initPortfolio` adds one key). -/
theorem debtChainInv_of_creditFrame {pid : Pubkey} {post : AccountDb} {D : Pubkey → Prop}
    {pKeys' : List Pubkey} {U' : Pubkey → Nat}
    (inv : DebtChainInv pid c pKeys U) (fr : CreditFrame c post D) (hNd' : pKeys'.Nodup)
    (hSub : ∀ q, q ∈ pKeys → q ∈ pKeys')
    (hDirtyPfl : ∀ k a, D k → post.accts k = some a → IsPflAcct pid a →
      k ∈ pKeys' ∧ ∀ j < 8, LegWellFormed pid post (legOf a j))
    (hDirtyMkt : ∀ k a, D k → post.accts k = some a → IsMktAcct pid a →
      MktDebtOk (mktOf a) (progMarketLegs pid k post pKeys') (U' k))
    (hDirtyMktMono : ∀ k m, D k → c.accts k = some m → (IsMktAcct pid m ∨ IsRetiredAcct pid m) →
      ∃ m', post.accts k = some m' ∧ (IsMktAcct pid m' ∨ IsRetiredAcct pid m'))
    (hCleanMkt : ∀ k a, ¬ D k → c.accts k = some a → IsMktAcct pid a →
      MktDebtOk (mktOf a) (progMarketLegs pid k post pKeys') (U' k)) :
    DebtChainInv pid post pKeys' U' := by
  have hMktMono : ∀ k m, c.accts k = some m → (IsMktAcct pid m ∨ IsRetiredAcct pid m) →
      ∃ m', post.accts k = some m' ∧ (IsMktAcct pid m' ∨ IsRetiredAcct pid m') := by
    intro k m hm hL
    by_cases hD : D k
    · exact hDirtyMktMono k m hD hm hL
    · obtain ⟨m', hm', ho, hd⟩ := fr.present k m hD hm
      exact ⟨m', hm', hL.imp (fun h => isMktAcct_of_eq ho.symm hd.symm h)
        (fun h => ⟨ho.trans h.1, hd ▸ h.2.1, by simp [hd, h.2.2]⟩)⟩
  refine ⟨hNd', ?_, ?_, ?_⟩
  · intro pk p hp hP
    by_cases hD : D pk
    · exact (hDirtyPfl pk p hD hp hP).1
    · cases hOld : c.accts pk with
      | none =>
        have hSz := (fr.absent pk hD hOld p hp).2
        exact ((by decide : (0 : Nat) ≠ portfolioLayout.totalSize.toNat) (hSz.symm.trans hP.2.1)).elim
      | some p0 =>
        obtain ⟨p', hp', ho, hd⟩ := fr.present pk p0 hD hOld
        cases Option.some.inj (hp'.symm.trans hp)
        exact hSub pk (inv.2.1 pk p0 hOld (isPflAcct_of_eq ho hd hP))
  · intro pk p hp hP j hj
    by_cases hD : D pk
    · exact (hDirtyPfl pk p hD hp hP).2 j hj
    · cases hOld : c.accts pk with
      | none =>
        have hSz := (fr.absent pk hD hOld p hp).2
        exact ((by decide : (0 : Nat) ≠ portfolioLayout.totalSize.toNat) (hSz.symm.trans hP.2.1)).elim
      | some p0 =>
        obtain ⟨p', hp', ho, hd⟩ := fr.present pk p0 hD hOld
        cases Option.some.inj (hp'.symm.trans hp)
        have hWf := inv.2.2.1 pk p0 hOld (isPflAcct_of_eq ho hd hP) j hj
        exact legWellFormed_of_mkt_mono hMktMono (by simpa only [legOf, hd] using hWf)
  · intro mk a ha hM
    by_cases hD : D mk
    · exact hDirtyMkt mk a hD ha hM
    · cases hOld : c.accts mk with
      | none =>
        have hSz := (fr.absent mk hD hOld a ha).2
        exact ((by decide : (0 : Nat) ≠ Market.size.toNat) (hSz.symm.trans hM.2.1)).elim
      | some a0 =>
        obtain ⟨a', ha', ho, hd⟩ := fr.present mk a0 hD hOld
        cases Option.some.inj (ha'.symm.trans ha)
        have hOk := hCleanMkt mk a0 hD hOld (isMktAcct_of_eq ho hd hM)
        simpa only [mktOf, hd] using hOk

/-- Helper: `progMarketLegs` is preserved when clean keys stay fixed and dirty keys preserve `pflLegsFor`. -/
theorem progMarketLegs_eq_of_creditFrame {pid mk : Pubkey} {post : AccountDb} {D : Pubkey → Prop}
    (fr : CreditFrame c post D)
    (hDirty : ∀ q, D q →
      (match post.accts q with | none => [] | some p => if IsPflAcct pid p then pflLegsFor mk p else []) =
      (match c.accts q with | none => [] | some p => if IsPflAcct pid p then pflLegsFor mk p else [])) :
    progMarketLegs pid mk post pKeys = progMarketLegs pid mk c pKeys := by
  apply progMarketLegs_eq_of_pointwise
  intro q _
  by_cases hD : D q
  · exact hDirty q hD
  · cases hOld : c.accts q with
    | none =>
      cases hNew : post.accts q with
      | none => rfl
      | some a' =>
        have hSz := (fr.absent q hD hOld a' hNew).2
        have hNP : ¬ IsPflAcct pid a' := fun h =>
          (by decide : (0 : Nat) ≠ portfolioLayout.totalSize.toNat) (hSz.symm.trans h.2.1)
        simp [hNP]
    | some a =>
      obtain ⟨a', ha', ho, hd⟩ := fr.present q a hD hOld
      rw [ha']
      have hIff : IsPflAcct pid a' ↔ IsPflAcct pid a :=
        ⟨fun h => isPflAcct_of_eq ho hd h, fun h => isPflAcct_of_eq ho.symm hd.symm h⟩
      by_cases hP : IsPflAcct pid a
      · simp only [hIff.mpr hP, hP, ↓reduceIte]
        exact pflLegsFor_of_data_eq hd
      · simp only [mt hIff.mp hP, hP, ↓reduceIte]

/-- `initDex` preserves `DebtChainInv` with zero debt. -/
theorem debtInitDex_pres (inv : DebtChainInv w.progId c pKeys U)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (run : LiveOp.initDex.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    DebtChainInv w.progId (commitTx c metas signers sPost) pKeys U := by
  obtain ⟨b, _, _, _, old, mid, hd, sd, hUninit, wd, wv, vsz, len, mem, header, tail⟩ :=
    initDex_effect bounds policy (Or.inr ⟨w.hProgNe2022, h22⟩) (fun h => initDex_unpack_default h) run
  have nd := b.allNonDup
  have tailHead : AccMemUnchanged mid sPost (b.tx.slotPtr 0) 88 := by
    apply tail.accMemUnchanged ((WireAuto.CpiBufAuto.inAccMem_slot (nd 0)).spanValid (by
      change 88 ≤ 88 + _ + _
      omega))
    intro x hx hit
    exact (Nat.not_le_of_lt hx.2)
      (dataPtr_toNat_of_lt (FrameAuto.header_end_lt (b := b.tx) (nd 0)) ▸ hit.1)
  have read : SlotReadback b.tx sPost 0 := (readback_of_header ⟨nd 0, wd⟩ (header.trans tailHead)).1
  have full := (tail.weaken (AbstractMarketSumsTransport.span_dirty b.tx 0 (nd 0) hd sd)).weaken
    fun _ => b.tx.inDirtyDataSlots_sub_inDirtySlots
  have same := (b.tx.slot_unchanged_of_memStackOr full (nd 3) (by decide)).1.readU64
    (off := ABI.accDataLenOffset) (b.tx.slot_spanValid (nd 3)).2 (vsz ▸ by decide)
  have len' : (sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset)).toNat ≤ 165 := by
    change mid.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) =
      sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) at same
    have h165 : (165 : UInt64).toNat = 165 := rfl
    have hLe := UInt64.le_iff_toNat_le.mp len
    rw [← same]
    omega
  have vp : (commitTx c metas signers sPost).accts b.vaultPdaKey = some
      (readChainAcctFromSlot sPost b.vaultPdaKey (b.tx.slotPtr 3) (b.tx.acct 3).executable) :=
    commitTx_writable_at_slot c metas signers sPost wv
      (Nat.lt_of_lt_of_le (3 : Fin 6).isLt b.tx.hLen) rfl (b.tx.hNonDup 3 (nd 3))
  have vpost : (readChainAcctFromSlot sPost b.vaultPdaKey (b.tx.slotPtr 3)
      (b.tx.acct 3).executable).data.size ≤ 165 := by
    rw [readChainAcctFromSlot_size]
    exact len'
  let D k := k = b.dexKey ∨ k = b.vaultPdaKey
  have inside : FrameAuto.WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
    FrameAuto.slot_subspan (nd 3)
      (by simp [FrameAuto.slotSize, ABI.accOwnerOffset, ABI.maxPermittedDataIncrease])
  have avoidD : SlotsAvoid c metas signers D (inSpan b.dexData Dex.size) :=
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0]) fun i hi =>
      Or.inl (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))).mono
        (AbstractMarketSumsTransport.span_dirty b.tx 0 (nd 0) hd sd)
  have avoidV : SlotsAvoid c metas signers D (inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213) :=
    (SlotsAvoid.of_dirtySlots (b := b.tx) (slots := [3]) fun i hi =>
      Or.inr (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))).mono fun _ hit =>
        ⟨3, by decide, nd 3, slot_contains_span inside hit⟩
  have fr := AbstractMarketSumsTransport.avoid_frame bounds (mem.trans tail)
    (((lamports_avoid b.tx (nd 1)).union avoidV).union avoidD)
  have rd0 : b.tx.acct 0 = old := AgaveAuto.acctOrEmpty_eq_of_lookup hd
  have hSzDPost : ((commitTx c metas signers sPost).acctOrEmpty b.dexKey).data.size = Dex.size.toNat :=
    read.data_size_eq.trans (rd0 ▸ sd)
  have hNoDirtyPost : ∀ k a, D k → (commitTx c metas signers sPost).accts k = some a →
      ¬ IsPflAcct w.progId a ∧ ¬ IsMktAcct w.progId a := by
    intro k a hD ha
    rcases hD with rfl | rfl
    · cases Option.some.inj (read.lookup.symm.trans ha)
      exact ⟨fun h => (by decide : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat) (hSzDPost.symm.trans h.2.1),
        fun h => (by decide : Dex.size.toNat ≠ Market.size.toNat) (hSzDPost.symm.trans h.2.1)⟩
    · cases Option.some.inj (vp.symm.trans ha)
      have h1 : 165 < portfolioLayout.totalSize.toNat := by decide
      have h2 : 165 < Market.size.toNat := by decide
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := h.2.1
        omega
      · have := h.2.1
        omega
  have hNoDirtyPre : ∀ k a, D k → c.accts k = some a →
      ¬ IsPflAcct w.progId a ∧ ¬ IsMktAcct w.progId a ∧ ¬ IsRetiredAcct w.progId a := by
    intro k a hD ha
    rcases hD with rfl | rfl
    · cases Option.some.inj (hd.symm.trans ha)
      refine ⟨fun h => (by decide : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat) (sd.symm.trans h.2.1),
        fun h => (by decide : Dex.size.toNat ≠ Market.size.toNat) (sd.symm.trans h.2.1),
        fun h => (by decide : (0 : UInt32) ≠ MAGIC_CLOSED) (hUninit.symm.trans h.2.2)⟩
    · have hV : a = b.tx.acct 3 := (AgaveAuto.acctOrEmpty_eq_of_lookup ha).symm
      have hVsz : a.data.size = 0 := hV ▸ vsz
      refine ⟨fun h => (by decide : (0 : Nat) ≠ portfolioLayout.totalSize.toNat) (hVsz.symm.trans h.2.1),
        fun h => (by decide : (0 : Nat) ≠ Market.size.toNat) (hVsz.symm.trans h.2.1), fun h => by
          have := h.2.1
          omega⟩
  have hLegs : ∀ mk, progMarketLegs w.progId mk (commitTx c metas signers sPost) pKeys =
      progMarketLegs w.progId mk c pKeys := fun mk =>
    progMarketLegs_eq_of_creditFrame fr fun q hD => by
      cases h2 : (commitTx c metas signers sPost).accts q with
      | none =>
        cases h1 : c.accts q with
        | none => rfl
        | some a => simp [(hNoDirtyPre q a hD h1).1]
      | some a' =>
        simp only [(hNoDirtyPost q a' hD h2).1, ↓reduceIte]
        cases h1 : c.accts q with
        | none => rfl
        | some a => simp [(hNoDirtyPre q a hD h1).1]
  refine debtChainInv_of_creditFrame inv fr inv.1 (fun _ h => h)
    (fun k a hD ha hP => ((hNoDirtyPost k a hD ha).1 hP).elim)
    (fun k a hD ha hM => ((hNoDirtyPost k a hD ha).2 hM).elim)
    (fun k m hD hm hL => hL.elim (fun h => ((hNoDirtyPre k m hD hm).2.1 h).elim)
      (fun h => ((hNoDirtyPre k m hD hm).2.2 h).elim))
    (fun k a _ ha hM => by
      rw [hLegs k]
      exact inv.2.2.2 k a ha hM)

/-- `startWindDown` preserves `DebtChainInv` with zero debt. -/
theorem debtStartWindDown_pres (inv : DebtChainInv w.progId c pKeys U)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.SimpleOps.handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () t) :
    DebtChainInv w.progId (commitTx c metas signers t) pKeys U := by
  obtain ⟨b, _, _, ⟨a, ha, hOwn, hSz, hdr⟩, _⟩ := (startWindDown_effect bounds run).1
  have mem := (startWindDown_effect bounds run).2 b
  have fr := AbstractMarketSumsTransport.avoid_frame bounds
    (mem.weaken (AbstractMarketSumsTransport.span_dirty b.tx 0 (b.allNonDup 0) b.mkt_some b.mkt_size))
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0]) (dirty := (· = b.mktKey)) fun i hi =>
      congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))
  have hNP : ¬ IsPflAcct w.progId a := fun h =>
    (by decide : Market.size.toNat ≠ portfolioLayout.totalSize.toNat) (hSz.symm.trans h.2.1)
  have hNP0 : ¬ IsPflAcct w.progId b.mktAcct := fun h =>
    (by decide : Market.size.toNat ≠ portfolioLayout.totalSize.toNat) (b.mkt_size.symm.trans h.2.1)
  have hLegs : ∀ mk, progMarketLegs w.progId mk (commitTx c metas signers t) pKeys =
      progMarketLegs w.progId mk c pKeys := fun mk =>
    progMarketLegs_eq_of_creditFrame fr fun q hq => by
      subst hq
      have hm0 : c.accts b.mktKey = some b.mktAcct := b.mkt_some
      rw [ha, hm0]
      simp only [ite_eq_right hNP, ite_eq_right hNP0]
  refine debtChainInv_of_creditFrame inv fr inv.1 (fun _ h => h)
    (fun k a' hq ha' hP => by
      subst hq
      cases Option.some.inj (ha.symm.trans ha')
      exact (hNP hP).elim)
    (fun k a' hq ha' hM => by
      subst hq
      cases Option.some.inj (ha.symm.trans ha')
      rw [hLegs b.mktKey]
      change mktOf a = { mktOf b.mktAcct with status := STATUS_WINDDOWN } at hdr
      have hOld : IsMktAcct w.progId b.mktAcct := ⟨b.mkt_owner, b.mkt_size, by
        have hm := congrArg Market.magic hdr
        exact hm.symm.trans hM.2.2⟩
      have ok := inv.2.2.2 b.mktKey b.mktAcct b.mkt_some hOld
      rw [hdr]
      exact ⟨ok.1, ok.2.1, fun hst => by
        dsimp only at hst
        exact absurd hst (by decide), fun hst => by
        dsimp only at hst
        exact absurd hst (by decide),
        ok.2.2.2.2.1, ok.2.2.2.2.2.1, ok.2.2.2.2.2.2.1, ok.2.2.2.2.2.2.2⟩)
    (fun k m hq hm hL => by
      subst hq
      cases Option.some.inj (b.mkt_some.symm.trans hm)
      change mktOf a = { mktOf b.mktAcct with status := STATUS_WINDDOWN } at hdr
      rcases hL with hM | hR
      · exact ⟨a, ha, Or.inl ⟨hOwn, hSz, (congrArg Market.magic hdr).trans hM.2.2⟩⟩
      · exact ((by decide : MAGIC_MARKET ≠ MAGIC_CLOSED) (b.mkt_magic.symm.trans hR.2.2)).elim)
    (fun k a' _ ha' hM => by
      rw [hLegs k]
      exact inv.2.2.2 k a' ha' hM)

#print axioms debtChainInv_of_creditFrame
#print axioms debtInitDex_pres
#print axioms debtStartWindDown_pres

end Percolator.Verify.AbstractResolveDebtSimpleA

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtSimpleA."
