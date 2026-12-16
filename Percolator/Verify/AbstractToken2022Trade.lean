/-
  Percolator.Verify.AbstractToken2022Trade — Compiled Token-2022 preservation for Op 11 (`trade`)
  and Op 23 (`tradeWithMatcher`).
-/
import Percolator.Verify.AbstractToken2022Simple
import Percolator.Verify.AbstractTradeWire3
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractToken2022Trade

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math LeanSVM.CPI
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.AgaveAuto LeanSVM.Verify.SymExec
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractTradeWire3
open Percolator.Verify.TypedVaultWire (DirtyOK)
open Percolator.Verify.AbstractToken2022Scope Percolator.Verify.AbstractToken2022Simple

private theorem pflExact_of_readBytes {s : SvmState} {p : Ptr} {a : ChainAcct}
    (hHdr : PortfolioHeader.readBytes a.data = PortfolioHeader.read s p)
    (hSlots : ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a.data j = Leg.read s (legPtrAt p (UInt64.ofNat j))) :
    PflExact s p ↔ PflMmExact a := by
  unfold PflExact PflMmExact pflOf
  rw [← hHdr]
  exact Eq.to_iff (congrArg (_ = List.sum ·) (List.map_congr_left fun j hj =>
    congrArg (fun L : Leg => if L.active = 0 then 0 else L.lockedMm.toNat) (hSlots j (List.mem_range.mp hj)).symm))

private theorem commitStructRelation {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {i : Fin n} {s : SvmState} (codec : TypedStructCodec α) (P : α → α → Prop) (hw : TxCommitFrame.WritableSlot b i)
    (fit : codec.size.toNat ≤ (b.acct i).data.size) (header : AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (rel : P (codec.read b.sPre (b.dataPtr i.val)) (codec.read s (b.dataPtr i.val))) :
    ∃ a, (commitTx c metas signers s).accts (b.key i) = some a ∧ a.owner = (b.acct i).owner ∧
      a.data.size = (b.acct i).data.size ∧ P (codec.readBytes (b.acct i).data) (codec.readBytes a.data) := by
  have after := (TxCommitFrame.readback_of_header hw header).1
  refine ⟨_, after.lookup, after.owner_eq, after.data_size_eq, ?_⟩
  rwa [← TxBuilderAuto.readStruct b hw.1 codec fit, after.readStruct codec fit]

private theorem dirtyOK_portfolio {w : TypedWorld} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {k : Nat} {b : TxSlotBundle c metas signers ix w.progId k} {sPost : SvmState} {i : Fin k}
    (o : Owned b i PflOff.size MAGIC_PORTFOLIO) (hHdr : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88)
    (hPres : PflPres b.sPre sPost (b.dataPtr i.val))
    (exact : (pflOf (b.acct i)).dex = w.dexKey → PflMmExact (b.acct i)) :
    DirtyOK w c (commitTx c metas signers sPost) (b.key i) := by
  have hFit : portfolioLayout.totalSize.toNat ≤ (b.acct i).data.size := Nat.le_of_eq o.is.2.1.symm
  obtain ⟨hPre, hLegs, _⟩ := portfolioLayout.readBytes_pre b o.nd hFit
  have hr := (TxCommitFrame.readback_of_header ⟨o.nd, o.wr⟩ hHdr).1
  obtain ⟨hPost, hLegs'⟩ := hr.readArray portfolioLayout hFit
  have link := (congrArg PortfolioHeader.dex hPost).trans (hPres.2.1.trans (congrArg _ hPre).symm)
  exact .of_lookups o.old hr.lookup (fun hm => absurd (hm.2.1.symm.trans (hr.data_size_eq.trans o.is.2.1)) (by decide))
    (fun _ hd => (pflExact_of_readBytes hPost hLegs').mp
      (hPres.2.2 ((pflExact_of_readBytes hPre hLegs).mpr (exact (link.symm.trans hd)))))
    (fun hm => absurd (hm.2.1.symm.trans o.is.2.1) (by decide))
    (fun hr => absurd (hr.2.2.symm.trans o.is.2.2) (by decide))

/-- Shared `commitTx` StepFacts lifter for BOTH Op 11 (`handleTrade`) and Op 23 (`handleTradeWithMatcher`). -/
private theorem commitTx_tradeOps_stepFacts {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {k : Nat}
    (b : TxSlotBundle c metas signers ix w.progId k) {sPost : SvmState} {iDex iPfl1 iPfl2 : Fin k}
    {mktSlots : List (Fin k)} {cpi dirty : List Nat}
    (dex : Owned b iDex Dex.size MAGIC_DEX) (pfl1 : Owned b iPfl1 PflOff.size MAGIC_PORTFOLIO)
    (pfl2 : Owned b iPfl2 PflOff.size MAGIC_PORTFOLIO)
    (hDPres : DexPres (Dex.read b.sPre (b.dataPtr iDex.val)) (Dex.read sPost (b.dataPtr iDex.val)))
    (hP1Pres : PflPres b.sPre sPost (b.dataPtr iPfl1.val))
    (hP2Pres : PflPres b.sPre sPost (b.dataPtr iPfl2.val))
    (hMktSpec : ∀ im ∈ mktSlots, Owned b im Market.size MAGIC_MARKET ∧
      MktPres (Market.read b.sPre (b.dataPtr im.val)) (Market.read sPost (b.dataPtr im.val)))
    (hMem : MemStackOr b.sPre sPost (fun x => b.inDirtySlots cpi x ∨ b.inDirtyDataSlots dirty x))
    (hData : ∀ i : Fin k, i.val ∈ dirty → i = iDex ∨ i = iPfl1 ∨ i = iPfl2 ∨ i ∈ mktSlots)
    (hCpi : ∀ i : Fin k, i.val ∈ cpi → b.key i ≠ w.vaultKey ∧
      (∃ oa : ChainAcct, c.accts (b.key i) = some oa ∧ oa.owner ≠ w.progId) ∧
      ∀ a', (commitTx c metas signers sPost).accts (b.key i) = some a' →
        a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET)
    (hInv : Inv w c) : Facts w (.live .trade) c (commitTx c metas signers sPost) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hMk, hPf⟩ := id hInv
  have hAll : MemStackOr b.sPre sPost (b.inDirtySlots (cpi ++ dirty)) := hMem.weaken fun _ hx =>
    hx.elim (fun ⟨i, hi, at_⟩ => ⟨i, List.mem_append_left _ hi, at_⟩) fun data =>
      (b.inDirtyDataSlots_sub_inDirtySlots data).elim fun i at_ => ⟨i, List.mem_append_right _ at_.1, at_.2⟩
  have kinds (i : Fin k) (hi : i.val ∈ cpi ++ dirty) := (List.mem_append.mp hi).imp (hCpi i) (hData i)
  have hHdr {i : Fin k} {size : UInt64} {magic : UInt32} (o : Owned b i size magic) :
      AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88 :=
    hdr_unchanged_of_memStackOr_dirtyDataSlots b hMem o.nd fun hi => (hCpi i hi).2.1.elim fun oa foreign =>
      foreign.2 ((congrArg ChainAcct.owner (Option.some.inj (foreign.1.symm.trans o.old))).trans o.is.1)
  let Dirty (key : Pubkey) := ∃ i : Fin k, i.val ∈ cpi ++ dirty ∧ b.nonDup i = true ∧ b.key i = key
  have hClean {key : Pubkey} {old : ChainAcct} (hOld : c.accts key = some old) (hKey : ¬ Dirty key) :
      (commitTx c metas signers sPost).accts key = some old :=
    (b.commitTx_untouched_of_memStackOr rfl hAll (fun i nd eq mem => hKey ⟨i, mem, nd, eq⟩)
      (notNew_of_present hOld)).trans hOld
  obtain ⟨d', hd', hDOwn, hDSz, hDex⟩ := commitStructRelation (svm_codec Dex) DexPres ⟨dex.nd, dex.wr⟩
    (Nat.le_of_eq dex.is.2.1.symm) (hHdr dex) hDPres
  change DexPres (dexOf (b.acct iDex)) (dexOf d') at hDex
  have hIsDex' : IsDexAcct w.progId d' := ⟨hDOwn.trans dex.is.1, hDSz.trans dex.is.2.1, hDex.1.trans dex.is.2.2⟩
  have hClash {α : Type} (f : ChainAcct → α) {db : AccountDb} {key : Pubkey} {a a' : ChainAcct} {x y : α}
      (ha : db.accts key = some a') (hb : db.accts key = some a) (h1 : f a' = x) (h2 : f a = y)
      (hxy : x ≠ y) : False := hxy (h1.symm.trans (Option.some.inj (ha.symm.trans hb) ▸ h2))
  refine stepFacts_core hInv Dirty (fun key a hk ha => ⟨a, hClean ha hk, rfl, rfl⟩)
    (fun key hk hOld a hPost => commitTx_preserves_pred_of_dirtySlots b
      (fun key a => c.accts key = none → ¬ Dirty key → a.owner = Pubkey.zero ∧ a.data.size = 0)
      (fun _ _ _ h => h) (fun _ _ _ _ => ⟨rfl, rfl⟩) (fun _ _ old missing _ => nomatch old.symm.trans missing)
      hAll (fun i hi nd _ _ _ h => False.elim (h ⟨i, hi, nd, rfl⟩)) key a hPost hOld hk) ?_ ?_
  · rintro key ⟨i, hi, nd, rfl⟩
    rcases kinds i hi with ⟨_, ⟨old, hOld, hNe⟩, hRet⟩ | rfl | rfl | rfl | hm
    · exact ⟨fun a ha hm _ => (hRet a ha).elim (fun _ => absurd hm.2.1 (by omega : a.data.size ≠ 464))
          (fun hM => absurd (hM.symm.trans hm.2.2) (by decide)),
        fun a ha hp _ => (hRet a ha).elim (fun _ => absurd hp.2.1 (by omega : a.data.size ≠ 976))
          (fun hM => absurd (hM.symm.trans hp.2.2) (by decide)),
        fun _ ha hm _ => (hClash (·.owner) ha hOld hm.1 rfl (Ne.symm hNe)).elim,
        fun _ ha hr => (hClash (·.owner) ha hOld hr.1 rfl (Ne.symm hNe)).elim⟩
    · exact DirtyOK.sized dex.old hd' (dex.is.2.1 ▸ by decide) (hIsDex'.2.1 ▸ by decide) (hIsDex'.2.1 ▸ by decide)
        (fun hr => absurd (hr.2.2.symm.trans dex.is.2.2) (by decide))
    · exact dirtyOK_portfolio pfl1 (hHdr pfl1) hP1Pres (hPf _ _ pfl1.old pfl1.is)
    · exact dirtyOK_portfolio pfl2 (hHdr pfl2) hP2Pres (hPf _ _ pfl2.old pfl2.is)
    · obtain ⟨o, hPres⟩ := hMktSpec i hm
      obtain ⟨post, hPost, hOwner, hSize, hPres'⟩ := commitStructRelation (svm_codec Market) MktPres ⟨o.nd, o.wr⟩
        (Nat.le_of_eq o.is.2.1.symm) (hHdr o) hPres
      exact TypedVaultWire.dirtyOK_market o.old hPost hOwner hSize o.is
        ⟨hPres'.2.1, hPres'.2.2.2.2.2.2.1, hPres'.1, hPres'.2.2.2.2.2.2.2⟩ (hMk _ _ o.old o.is)
  · intro d v hd hv hIsD0 hVk hBk hIsV hMint hOwn hDel hBack
    have noHit {key : Pubkey} {a : ChainAcct} (hA : c.accts key = some a)
        (hCpiNe : ∀ i : Fin k, i.val ∈ cpi → b.key i = key → False)
        (hDxNe : b.key iDex = key → False) (hSzP : a.data.size ≠ 976) (hSzM : a.data.size ≠ 464) : ¬ Dirty key := by
      rintro ⟨i, hi, _, hk⟩
      have h' : c.accts (b.key i) = some a := hk ▸ hA
      rcases List.mem_append.mp hi with hC | hD
      · exact hCpiNe i hC hk
      · rcases hData i hD with rfl | rfl | rfl | hm
        · exact hDxNe hk
        · exact hClash (·.data.size) pfl1.old h' pfl1.is.2.1 rfl (Ne.symm hSzP)
        · exact hClash (·.data.size) pfl2.old h' pfl2.is.2.1 rfl (Ne.symm hSzP)
        · exact hClash (·.data.size) (hMktSpec i hm).1.old h' (hMktSpec i hm).1.is.2.1 rfl (Ne.symm hSzM)
    have vSz := ((isCollateralTokenFor_2022_iff v).mp hIsV).2.1
    have hv' := hClean hv (noHit hv (fun i hi hk => (hCpi i hi).1 hk)
      (fun hk => hClash (·.data.size) dex.old (hk ▸ hv) dex.is.2.1 vSz (by decide))
      (vSz ▸ by decide) (vSz ▸ by decide))
    by_cases hk : b.key iDex = w.dexKey
    · obtain rfl := Option.some.inj (dex.old.symm.trans (hk.symm ▸ hd))
      exact ⟨d', v, hk ▸ hd', hIsDex', hDex.2.2.1.trans hVk, hDex.2.2.2.2 hBk, hDex.2.1, hv', hIsV,
        hMint.trans hDex.2.1.symm, hOwn, hDel, hDex.2.2.2.1.symm ▸ hBack,
        Nat.le_of_eq (congrArg (_ + UInt64.toNat ·) hDex.2.2.2.1), fun _ => Nat.le_refl _⟩
    · have hd' := hClean hd (noHit hd (fun i hi he =>
          let ⟨_, ⟨oa, ha, hNe⟩, _⟩ := hCpi i hi
          hClash (·.owner) ha (he ▸ hd) rfl hIsD0.1 hNe) hk
        (hIsD0.2.1 ▸ by decide) (hIsD0.2.1 ▸ by decide))
      exact ⟨d, v, hd', hIsD0, hVk, hBk, rfl, hv', hIsV, hMint, hOwn, hDel, hBack,
        Nat.le_refl _, fun _ => Nat.le_refl _⟩

theorem handleTradeWithMatcher_core_spec
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (notToken2022 : (metas[4]?).map TxAccMeta.key ≠ some splToken2022ProgId)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∀ w : TypedWorld, w.progId = progId → Inv w c →
      Facts w (.live .trade) c (commitTx c metas signers sPost) := by
  obtain ⟨c0, p0⟩ := op23_run_spec hB hPol hRun
  have hMLen := c0.hMLen
  rintro w rfl hInv
  obtain ⟨_, v, _, _, _, _, hv, hvSpec, _⟩ := id hInv
  refine commitTx_tradeOps_stepFacts (fullBundle hB w.progId) (cpi := [5])
    (mktSlots := (List.finRange c0.k8.toUInt64.toNat).map fun idx => ⟨6 + idx.val, by omega⟩)
    c0.dex c0.taker c0.lp (p0.hDPreEq ▸ p0.hDOut) (p0.hP1Pre.trans p0.hP1Out)
    (p0.hP3Pre.trans p0.hP3Out) ?_ (c0.hSettleMemPre.trans_union p0.hLoopStack)
    (fun i hi => by simpa [Fin.ext_iff, Fin.exists_iff] using hi) ?_ hInv
  · intro im him
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp him
    exact ⟨c0.mkts j.val j.isLt, p0.hMktPreEq j.val j.isLt ▸ p0.hMktsOut j.val j.isLt⟩
  · intro i hi
    obtain rfl : i = ⟨5, by omega⟩ := Fin.ext (List.mem_singleton.mp hi)
    refine ⟨fun hEq => ?_, ⟨c0.mcAcct, c0.hMcSome, c0.hMcOwnEq ▸ c0.hProg4Ne⟩, p0.hSlot5Magic⟩
    cases c0.hMcSome.symm.trans (hEq ▸ hv)
    apply notToken2022
    rw [List.getElem?_eq_getElem (by omega), Option.map_some]
    exact congrArg some (c0.hMcOwnEq.symm.trans ((isCollateralTokenFor_2022_iff _).mp hvSpec).1)

/-- Direct trading reuses its public executed Core certificate. -/
theorem trade {w : TypedWorld} {c metas signers ix hCpi post}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : LiveOp.trade.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
    (inv : Inv w c) :
    Inv w (commitTx c metas signers post) ∧ w.Frozen c (commitTx c metas signers post) := by
  obtain ⟨len, k, dex, market, left, right, body⟩ := handleTrade_core_spec w bounds run
  let b := fullBundle bounds w.progId
  obtain ⟨dexEffect, marketEffect, leftEffect, rightEffect, _⟩ := body.effect
  have facts := commitTx_tradeOps_stepFacts b (mktSlots := [⟨1, by omega⟩]) (cpi := []) dex left right
    dexEffect leftEffect rightEffect (fun _ hm => List.mem_singleton.mp hm ▸ ⟨market, marketEffect⟩)
    ((body.frame.to_memStackOr (Nat.le_refl _)).weaken fun _ h =>
      .inr (dataSlots_wall dex market left right _ h))
    (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff] at hi ⊢
      omega)
    (fun _ h => nomatch h) inv
  exact ⟨facts.1, facts.2.1⟩

/-- Matcher trading preserves Token-2022 custody with a foreign matcher program. -/
theorem tradeWithMatcher {w : TypedWorld} {c metas signers ix hCpi post}
    (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
    (notToken2022 : (metas[4]?).map TxAccMeta.key ≠ some splToken2022ProgId)
    (run : LiveOp.tradeWithMatcher.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
    (inv : Inv w c) :
    Inv w (commitTx c metas signers post) ∧ w.Frozen c (commitTx c metas signers post) := by
  have result := handleTradeWithMatcher_core_spec bounds policy.toAgave notToken2022 run w rfl inv
  exact ⟨result.1, result.2.1⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractToken2022Trade."
end Percolator.Verify.AbstractToken2022Trade
