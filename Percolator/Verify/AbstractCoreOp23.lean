/-
  Percolator.Verify.AbstractCoreOp23
  Commit-level readback for compiled `handleTradeWithMatcher` (Op 23), connecting
  `AbstractTradeWire3.op23_run_spec` to `AbsRel`.
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCoreHelpers
import Percolator.Verify.AbstractCoreTradeBridge
import Percolator.Verify.AbstractCoreOp10Op11
import Percolator.Verify.AbstractTradeWire3
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCoreOp23

open LeanSVM LeanSVM.Verify LeanSVM.Verify.AgaveAuto Percolator
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractTradeWire3
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCoreTradeBridge Percolator.Verify.AbstractCoreOp10Op11

private theorem nodup_map_of_inj {α β : Type} {f : α → β} {xs : List α}
    (hNd : xs.Nodup) (hInj : ∀ a b, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons hd tl ih =>
    obtain ⟨hNot, hTl⟩ := List.nodup_cons.mp hNd
    refine List.nodup_cons.mpr ⟨fun hMem => ?_, ih hTl⟩
    obtain ⟨y, hy, hEq⟩ := List.mem_map.mp hMem
    exact hNot (hInj y hd hEq ▸ hy)

/-- Commit-level effect of `handleTradeWithMatcher` (Op 23) for any `progId`. -/
theorem matcher_commit_effect {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (hR : AbsRel progId c w) (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ (dexKey takerKey lpKey ctxKey : Pubkey) (mktUpds : List (Pubkey × Market))
      (d d' : Dex) (pT pT' pL pL' : PortfolioState) (spl' : Pubkey → Option Nat),
      AbsRel progId (commitTx c metas signers post) { w with
        dex := mapUpdate w.dex dexKey d', markets := mapUpdateList w.markets mktUpds
        portfolios := mapUpdate (mapUpdate w.portfolios takerKey pT') lpKey pL', splBalances := spl' } ∧
      w.dex dexKey = some d ∧ w.portfolios takerKey = some pT ∧ w.portfolios lpKey = some pL ∧
      takerKey ≠ lpKey ∧ pT.hdr.dex = dexKey ∧ pL.hdr.dex = dexKey ∧
      w.splBalances ctxKey = none ∧ (∀ k, k ≠ ctxKey → spl' k = w.splBalances k) ∧
      DexPres d d' ∧ pT'.hdr.dex = pT.hdr.dex ∧ pL'.hdr.dex = pL.hdr.dex ∧
      pT'.hdr.capital.toNat + pT'.hdr.totalLockedMm.toNat +
        pL'.hdr.capital.toNat + pL'.hdr.totalLockedMm.toNat + d.totalCapital.toNat =
        pT.hdr.capital.toNat + pT.hdr.totalLockedMm.toNat +
        pL.hdr.capital.toNat + pL.hdr.totalLockedMm.toNat + d'.totalCapital.toNat ∧
      (mktUpds.map Prod.fst).Nodup ∧
      (∀ kv ∈ mktUpds, ∃ m, w.markets kv.1 = some m ∧ MktPres m kv.2 ∧
        kv.2.buffer = m.buffer ∧ kv.2.cumBadDebtPaid = m.cumBadDebtPaid) ∧
      (∀ k, k ≠ dexKey → k ≠ takerKey → k ≠ lpKey → k ≠ ctxKey →
        (∀ kv ∈ mktUpds, kv.1 ≠ k) → AcctUntouched c (commitTx c metas signers post) k) ∧
      ∃ mc, c.accts ctxKey = some mc ∧ mc.owner ≠ progId := by
  let b := fullBundle hB progId
  obtain ⟨r, p⟩ := op23_run_spec hB hPol hRun
  have hMLen := r.hMLen
  let kN := r.k8.toUInt64.toNat
  let mktUpds : List (Pubkey × Market) := (List.finRange kN).map fun j =>
    (b.key ⟨6 + j.val, by omega⟩, Market.read post (b.dataPtr (6 + j.val)))
  have hMem : MemStackOr b.sPre post (fun x => b.inDirtySlots [5] x ∨
      b.inDirtyDataSlots (0 :: 1 :: 3 :: (List.range kN).map (6 + ·)) x) :=
    r.hSettleMemPre.trans_union p.hLoopStack
  have hHdr {i : Fin metas.length} {sz : UInt64} {mg : UInt32} (o : Owned b i sz mg) :
      AccMemUnchanged b.sPre post (b.slotPtr i.val) 88 :=
    hdr_unchanged_of_memStackOr_dirtyDataSlots b hMem o.nd fun hi => by
      have h5 : i = ⟨5, by omega⟩ := Fin.ext (List.mem_singleton.mp hi)
      subst h5
      exact r.hProg4Ne (r.hMcOwnEq.symm.trans (Option.some.inj (r.hMcSome.symm.trans o.old) ▸ o.is.1))
  have r0 := (TxCommitFrame.readback_of_header (b := b) (i := ⟨0, by omega⟩) ⟨r.dex.nd, r.dex.wr⟩ (hHdr r.dex)).1
  have r1 := (TxCommitFrame.readback_of_header (b := b) (i := ⟨1, by omega⟩) ⟨r.taker.nd, r.taker.wr⟩ (hHdr r.taker)).1
  have r3 := (TxCommitFrame.readback_of_header (b := b) (i := ⟨3, by omega⟩) ⟨r.lp.nd, r.lp.wr⟩ (hHdr r.lp)).1
  have rD' : dexOf ((commitTx c metas signers post).acctOrEmpty (b.key ⟨0, by omega⟩)) = Dex.read post (b.dataPtr 0) :=
    r0.readStruct (svm_codec Dex) (Nat.le_of_eq r.dex.is.2.1.symm)
  obtain ⟨rT', rTL'⟩ := r1.readArray portfolioLayout (Nat.le_of_eq r.taker.is.2.1.symm)
  obtain ⟨rL', rLL'⟩ := r3.readArray portfolioLayout (Nat.le_of_eq r.lp.is.2.1.symm)
  have hDP : DexPres (dexOf (b.acct ⟨0, by omega⟩)) (Dex.read post (b.dataPtr 0)) := by
    have := p.hDPreEq ▸ p.hDOut
    rwa [(Dex.readBytes_eq_read_pre b r.dex.nd (Nat.le_of_eq r.dex.is.2.1.symm)).symm] at this
  have hP1 := p.hP1Pre.trans p.hP1Out
  have hP3 := p.hP3Pre.trans p.hP3Out
  have hTPre := PortfolioHeader.readBytes_eq_read_pre b r.taker.nd
    (Nat.le_trans (by decide) (Nat.le_of_eq r.taker.is.2.1.symm))
  have hLPre := PortfolioHeader.readBytes_eq_read_pre b r.lp.nd
    (Nat.le_trans (by decide) (Nat.le_of_eq r.lp.is.2.1.symm))
  have hNdM : (mktUpds.map Prod.fst).Nodup := by
    rw [show mktUpds.map Prod.fst = (List.finRange kN).map fun j => b.key ⟨6 + j.val, by omega⟩ by simp [mktUpds]]
    exact nodup_map_of_inj (List.nodup_finRange kN) fun i j hEq => by
      by_cases hne : i = j
      · exact hne
      · exact False.elim (b.key_ne (fun h => hne (Fin.ext (by
          have hv := congrArg Fin.val h
          dsimp at hv
          omega))) (r.mkts i.val i.isLt).nd (r.mkts j.val j.isLt).nd hEq)
  have hMktOk (kv : Pubkey × Market) (hkv : kv ∈ mktUpds) :
      (∃ aM aM', c.accts kv.1 = some aM ∧ aM.data.size = 464 ∧
        (commitTx c metas signers post).accts kv.1 = some aM' ∧ IsMktAcct progId aM' ∧ mktOf aM' = kv.2) ∧
      (∃ m, w.markets kv.1 = some m ∧ MktPres m kv.2 ∧
        kv.2.buffer = m.buffer ∧ kv.2.cumBadDebtPaid = m.cumBadDebtPaid) := by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hkv
    have om := r.mkts j.val j.isLt
    have rm := (TxCommitFrame.readback_of_header (b := b) (i := ⟨6 + j.val, by omega⟩) ⟨om.nd, om.wr⟩ (hHdr om)).1
    have rM' : mktOf ((commitTx c metas signers post).acctOrEmpty (b.key ⟨6 + j.val, by omega⟩)) =
        Market.read post (b.dataPtr (6 + j.val)) := rm.readStruct (svm_codec Market) (Nat.le_of_eq om.is.2.1.symm)
    have hMP : MktPres (mktOf (b.acct ⟨6 + j.val, by omega⟩)) (Market.read post (b.dataPtr (6 + j.val))) := by
      have := p.hMktPreEq j.val j.isLt ▸ p.hMktsOut j.val j.isLt
      rwa [(Market.readBytes_eq_read_pre b om.nd (Nat.le_of_eq om.is.2.1.symm)).symm] at this
    have hBD : (Market.read post (b.dataPtr (6 + j.val))).buffer = (mktOf (b.acct ⟨6 + j.val, by omega⟩)).buffer ∧
        (Market.read post (b.dataPtr (6 + j.val))).cumBadDebtPaid =
          (mktOf (b.acct ⟨6 + j.val, by omega⟩)).cumBadDebtPaid := by
      have := p.hMktPreEq j.val j.isLt ▸ p.hMktsBadDebt j.val j.isLt
      rwa [(Market.readBytes_eq_read_pre b om.nd (Nat.le_of_eq om.is.2.1.symm)).symm] at this
    exact ⟨⟨_, _, om.old, mkt_size_val ▸ om.is.2.1, rm.lookup,
      ⟨rm.owner_eq.trans om.is.1, rm.data_size_eq.trans om.is.2.1,
        (congrArg Market.magic rM').trans (hMP.1.trans om.is.2.2)⟩,
      rM'⟩, ⟨mktOf (b.acct ⟨6 + j.val, by omega⟩), (hR.mktRel _ _).mpr ⟨_, om.old, om.is, rfl⟩,
        hMP, hBD.1, hBD.2⟩⟩
  have hAvoid : SlotsAvoid c metas signers
      (fun k => k = b.key ⟨0, by omega⟩ ∨ k = b.key ⟨1, by omega⟩ ∨ k = b.key ⟨3, by omega⟩ ∨
        k = b.key ⟨5, by omega⟩ ∨ ∃ kv ∈ mktUpds, kv.1 = k)
      (fun x => b.inDirtySlots [5] x ∨ b.inDirtyDataSlots (0 :: 1 :: 3 :: (List.range kN).map (6 + ·)) x) := by
    apply SlotsAvoid.union
    · exact SlotsAvoid.of_dirtySlots fun i hi => by
        obtain rfl : i = ⟨5, by omega⟩ := Fin.ext (List.mem_singleton.mp hi)
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact SlotsAvoid.of_dirtyDataSlots fun i hi => by
        simp only [List.mem_cons, List.mem_map, List.mem_range] at hi
        rcases hi with h | h | h | ⟨j, hj, h⟩
        · exact Or.inl (congrArg b.key (Fin.ext h))
        · exact Or.inr (Or.inl (congrArg b.key (Fin.ext h)))
        · exact Or.inr (Or.inr (Or.inl (congrArg b.key (Fin.ext h))))
        · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨(b.key ⟨6 + j, by omega⟩, Market.read post (b.dataPtr (6 + j))),
            List.mem_map.mpr ⟨⟨j, hj⟩, List.mem_finRange _, rfl⟩, congrArg b.key (Fin.ext h)⟩)))
  have hAg := accountFrame_of_avoid (pid := progId) hB rfl hMem hAvoid
  let pTPost : PortfolioState :=
    ⟨PortfolioHeader.read post (b.dataPtr 1), fun j => Leg.read post (legPtrAt (b.dataPtr 1) (UInt64.ofNat j.val))⟩
  let pLPost : PortfolioState :=
    ⟨PortfolioHeader.read post (b.dataPtr 3), fun j => Leg.read post (legPtrAt (b.dataPtr 3) (UInt64.ofNat j.val))⟩
  exact ⟨b.key ⟨0, by omega⟩, b.key ⟨1, by omega⟩, b.key ⟨3, by omega⟩, b.key ⟨5, by omega⟩, mktUpds,
    dexOf (b.acct ⟨0, by omega⟩), Dex.read post (b.dataPtr 0),
    ⟨pflOf (b.acct ⟨1, by omega⟩), fun j => legOf (b.acct ⟨1, by omega⟩) j.val⟩, pTPost,
    ⟨pflOf (b.acct ⟨3, by omega⟩), fun j => legOf (b.acct ⟨3, by omega⟩) j.val⟩, pLPost,
    fun k => if k = b.key ⟨5, by omega⟩ then (abstractOf progId (commitTx c metas signers post)).splBalances
      (b.key ⟨5, by omega⟩) else w.splBalances k,
    absRel_tradeK_step (c' := commitTx c metas signers post) (p1' := pTPost) (p2' := pLPost)
      hR rfl hNdM r.dex.old (dex_size_val ▸ r.dex.is.2.1)
      r.taker.old (pfl_size_val ▸ r.taker.is.2.1) r.lp.old (pfl_size_val ▸ r.lp.is.2.1)
      r.hMcSome (fun h => r.hProg4Ne (r.hMcOwnEq.symm.trans h)) p.hSlot5Magic (fun kv hkv => (hMktOk kv hkv).1)
      r0.lookup ⟨r0.owner_eq.trans r.dex.is.1, r0.data_size_eq.trans r.dex.is.2.1,
        (congrArg Dex.magic rD').trans (hDP.1.trans r.dex.is.2.2)⟩ rD'
      r1.lookup ⟨r1.owner_eq.trans r.taker.is.1, r1.data_size_eq.trans r.taker.is.2.1,
        (congrArg PortfolioHeader.magic rT').trans
          (hP1.1.trans ((congrArg PortfolioHeader.magic hTPre.symm).trans r.taker.is.2.2))⟩
        rT' (fun j => rTL' j.val j.isLt)
      r3.lookup ⟨r3.owner_eq.trans r.lp.is.1, r3.data_size_eq.trans r.lp.is.2.1,
        (congrArg PortfolioHeader.magic rL').trans
          (hP3.1.trans ((congrArg PortfolioHeader.magic hLPre.symm).trans r.lp.is.2.2))⟩
        rL' (fun j => rLL' j.val j.isLt)
      (fun k h0 h1 h3 h5 hM => acct_untouched_of_frame hAg fun h =>
        h.elim h0 fun h' => h'.elim h1 fun h'' => h''.elim h3 fun h''' =>
          h'''.elim h5 fun ⟨kv, hm, eq⟩ => hM kv hm eq),
    (hR.dexRel _ _).mpr ⟨_, r.dex.old, r.dex.is, rfl⟩,
    (hR.pflRel _ _).mpr ⟨_, r.taker.old, r.taker.is, rfl, fun _ => rfl⟩,
    (hR.pflRel _ _).mpr ⟨_, r.lp.old, r.lp.is, rfl, fun _ => rfl⟩,
    b.key_ne (by simp [Fin.ext_iff]) r.taker.nd r.lp.nd,
    hTPre.symm ▸ r.linkL, hLPre.symm ▸ r.linkR,
    by cases hLk : w.splBalances (b.key ⟨5, by omega⟩) with
       | none => rfl
       | some bal =>
         obtain ⟨a, ha, hSpl, _⟩ := (hR.splRel _ _).mp hLk
         exact absurd (r.hMcOwnEq.symm.trans (Option.some.inj (r.hMcSome.symm.trans ha) ▸ hSpl.1)) r.hNotSpl,
    fun k hk => by simp [hk], hDP,
    hP1.2.1.trans (congrArg PortfolioHeader.dex hTPre.symm),
    hP3.2.1.trans (congrArg PortfolioHeader.dex hLPre.symm), by
      have hCr := p.hLoopCredit
      unfold TradeCreditFlow at hCr
      rw [p.hDPreEq, p.hLPreEq, p.hRPreEq,
        ← Dex.readBytes_eq_read_pre b r.dex.nd (Nat.le_of_eq r.dex.is.2.1.symm),
        ← hTPre, ← hLPre] at hCr
      dsimp only [b, pTPost, pLPost, dexOf, pflOf] at hCr ⊢
      omega,
    hNdM, fun kv hkv => (hMktOk kv hkv).2,
    fun k h0 h1 h3 h5 hM => acct_untouched_of_frame hAg fun h =>
      h.elim h0 fun h' => h'.elim h1 fun h'' => h''.elim h3 fun h''' =>
        h'''.elim h5 fun ⟨kv, hm, eq⟩ => hM kv hm eq,
    r.mcAcct, r.hMcSome, fun h => r.hProg4Ne (r.hMcOwnEq.symm.trans h)⟩

end Percolator.Verify.AbstractCoreOp23

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreOp23."
