/-
  Percolator.Verify.AbstractToken2022Simple — Compiled Token-2022 `StepFacts` core,
  local simple ops (`initPortfolio`, `startWindDown`, `setPortfolioMatcher`),
  and `updateOracle` / `createMarket` preservation.
-/
import Percolator.Verify.AbstractToken2022Scope
import Percolator.Verify.AbstractSimpleSpecs
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractToken2022Simple

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.FrameAuto LeanSVM.Verify.AgaveAuto
open Percolator Percolator.TypedAccounts Percolator.Core.SimpleOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractSimpleSpecs
open Percolator.Verify.TypedVaultWire (DirtyOK dirtyOK_market not_mkt not_pfl not_retired)
open Percolator.Verify.TypedSimpleWire (acct_eq acctOrEmpty_some_eq accountFrame_of_avoid
  in_slot_dirty lamports_avoid)
open Percolator.Verify.AbstractToken2022Scope

/-- Different record sizes separate a local update from the tracked DEX and Token-2022 vault. -/
theorem token2022_sized_local_preserves_globalInv {w : TypedWorld} {c c' : AccountDb}
    {key : Pubkey} {old : ChainAcct} (found : c.accts key = some old)
    (notDex : old.data.size ≠ Dex.size.toNat) (notVault : old.data.size ≠ 165)
    (keep : ∀ k, k ≠ key → c'.accts k = c.accts k)
    (dirty : DirtyOK w c c' key) (inv : Inv w c) :
    Inv w c' ∧ w.Frozen c c' := by
  have neV : w.vaultKey ≠ key := ((key_ne_of_size inv).1 (acctOrEmpty_some_eq found ▸ notVault)).symm
  have neD : w.dexKey ≠ key := ((key_ne_of_size inv).2 (acctOrEmpty_some_eq found ▸ notDex)).symm
  obtain ⟨d, v, hd, typed, vault, buckets, hv, token, mint, owner, delegate, backing, markets, portfolios⟩ := inv
  refine ⟨⟨d, v, (keep _ neD).trans hd, typed, vault, buckets, (keep _ neV).trans hv,
    token, mint, owner, delegate, backing,
    fun k a h hm l => by
      by_cases eq : k = key
      · subst k
        exact dirty.mkt a h hm l
      · exact markets k a ((keep k eq).symm.trans h) hm l,
    fun k a h hp l => by
      by_cases eq : k = key
      · subst k
        exact dirty.pfl a h hp l
      · exact portfolios k a ((keep k eq).symm.trans h) hp l⟩,
    ⟨fun a h ht => ⟨a, (keep _ neD).trans h, ht, rfl, rfl⟩,
     fun k a h hm l => by
       by_cases eq : k = key
       · subst k
         exact dirty.fmkt a h hm l
       · exact ⟨a, (keep k eq).trans h, Or.inl ⟨hm, l, rfl⟩⟩,
     fun k a h hr => by
       by_cases eq : k = key
       · subst k
         exact dirty.fret a h hr
       · exact ⟨a, (keep k eq).trans h, hr⟩⟩⟩

/-- Successful Core portfolio initialization, including its committed zero-leg invariant. -/
theorem token2022_initPortfolio_preserves_globalInv {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (present : ∀ k, c.accts k = none → metaIsWritable metas k = false)
    (run : LiveOp.initPortfolio.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
    (inv : Inv w c) :
    Inv w (commitTx c metas signers post) ∧ w.Frozen c (commitTx c metas signers post) := by
  obtain ⟨t, run, committed⟩ := TypedSimpleWire.simple_default_run (by simp) run
  rw [← committed]
  obtain ⟨b, _, ⟨a, found, _, size, header, legs⟩, keep⟩ := (initPortfolio_effect bounds run).1
  obtain ⟨old, oldFound, oldSize, oldMagic, _⟩ := (initPortfolio_effect bounds run).2 b
  refine token2022_sized_local_preserves_globalInv oldFound (oldSize ▸ by decide) (oldSize ▸ by decide)
    (fun k d => keep k d (present k)) (.of_lookups oldFound found (absurd · (not_mkt size))
      (fun _ _ => ?_) (absurd · (not_mkt oldSize)) (absurd · (not_retired oldMagic))) inv
  refine (congrArg UInt64.toNat (congrArg PortfolioHeader.totalLockedMm header)).trans
    (List.sum_eq_zero_iff_forall_eq_nat.mpr fun x hx => ?_).symm
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  have act : (legOf a j).active = 0 :=
    (congrArg Leg.active (legs j (List.mem_range.mp hj))).trans (by decide +kernel)
  simp only [act, ↓reduceIte]

/-- Permissionless wind-down preserves Token-2022 custody and every tracked record invariant. -/
theorem token2022_startWindDown_preserves_globalInv {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (present : ∀ k, c.accts k = none → metaIsWritable metas k = false)
    (run : LiveOp.startWindDown.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
    (inv : Inv w c) :
    Inv w (commitTx c metas signers post) ∧ w.Frozen c (commitTx c metas signers post) := by
  obtain ⟨t, run, committed⟩ := TypedSimpleWire.simple_default_run (by simp) run
  rw [← committed]
  obtain ⟨b, _, _, ⟨a, found, owner, size, read⟩, keep⟩ := (startWindDown_effect bounds run).1
  exact token2022_sized_local_preserves_globalInv b.mkt_some (b.mkt_size ▸ by decide) (b.mkt_size ▸ by decide)
    (fun k d => keep k d (present k))
    (dirtyOK_mkt_upd inv b.mkt_some found (owner.trans b.mkt_owner.symm) (size.trans b.mkt_size.symm)
      b.mkt_owner b.mkt_size b.mkt_magic (au := ({· with status := STATUS_WINDDOWN}))
      (fun _ => ⟨rfl, rfl, rfl, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        fun hs => absurd hs (by decide : STATUS_WINDDOWN ≠ STATUS_RESOLVED)⟩⟩) read) inv

/-- Matcher configuration changes neither locked margin nor any leg or custody record. -/
theorem token2022_setPortfolioMatcher_preserves_globalInv {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (present : ∀ k, c.accts k = none → metaIsWritable metas k = false)
    (run : LiveOp.setPortfolioMatcher.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
    (inv : Inv w c) :
    Inv w (commitTx c metas signers post) ∧ w.Frozen c (commitTx c metas signers post) := by
  obtain ⟨t, run, committed⟩ := TypedSimpleWire.simple_default_run (by simp) run
  rw [← committed]
  obtain ⟨b, old, oldFound, _, _, a, found, _, size, header, legs, keep⟩ :=
    (setPortfolioMatcher_effect bounds run).1
  obtain ⟨_, oldFound', owner, oldSize, magic, _⟩ := (setPortfolioMatcher_effect bounds run).2 b
  cases oldFound'.symm.trans oldFound
  have sz := oldSize.trans (congrArg UInt64.toNat portfolioLayout_totalSize)
  refine token2022_sized_local_preserves_globalInv oldFound (oldSize ▸ by decide) (oldSize ▸ by decide)
    (fun k d => keep k d (present k))
    (dirtyOK_pfl_upd inv oldFound found (size.trans sz.symm) owner sz magic
      (au := fun f => {f with matcherCtx := (metas[2]?).map TxAccMeta.key |>.getD Pubkey.zero})
      (fun _ => ⟨rfl, rfl⟩) header fun j hj => ?_) inv
  rw [← portfolioLayout.slotListBytes_getElem a.data hj, ← portfolioLayout.slotListBytes_getElem old.data hj]
  simp only [legs]

section StepCore
variable {w : TypedWorld} {o : LiveOp} {c : AccountDb}
  {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {p : Pubkey}
  {n : Nat} {sPost : SvmState}

/-- Handler rewriting only `DirtyKeys` (with `DirtyOK`) whose DEX + vault post-state matches `hDV`. -/
theorem stepFacts_core (hInv : Inv w c) (DirtyKeys : Pubkey → Prop)
    (hOth : ∀ k a, ¬ DirtyKeys k → c.accts k = some a →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (hOthN : ∀ k, ¬ DirtyKeys k → c.accts k = none →
      ∀ a', (commitTx c metas signers sPost).accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0)
    (hDirty : ∀ k, DirtyKeys k → DirtyOK w c (commitTx c metas signers sPost) k)
    (hDV : ∀ dA vA, c.accts w.dexKey = some dA → c.accts w.vaultKey = some vA → IsDexAcct w.progId dA →
      (dexOf dA).vaultPda = w.vaultKey → DexBucketsConserved (dexOf dA) → vA.isCollateralTokenFor splToken2022ProgId →
      vA.splMint = (dexOf dA).quoteMint → vA.splOwner = w.vaultKey → vA.splDelegateOpt = 0 →
      (dexOf dA).vaultBalance.toNat ≤ vA.splAmount.toNat → ∃ dA' vA',
      (commitTx c metas signers sPost).accts w.dexKey = some dA' ∧ IsDexAcct w.progId dA' ∧
      (dexOf dA').vaultPda = w.vaultKey ∧ DexBucketsConserved (dexOf dA') ∧
      (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧
      (commitTx c metas signers sPost).accts w.vaultKey = some vA' ∧ vA'.isCollateralTokenFor splToken2022ProgId ∧
      vA'.splMint = (dexOf dA').quoteMint ∧ vA'.splOwner = w.vaultKey ∧ vA'.splDelegateOpt = 0 ∧
      (dexOf dA').vaultBalance.toNat ≤ vA'.splAmount.toNat ∧
      vA.splAmount.toNat + (dexOf dA').vaultBalance.toNat ≤ vA'.splAmount.toNat + (dexOf dA).vaultBalance.toNat ∧
      (o.isOutflow = false → vA.splAmount.toNat ≤ vA'.splAmount.toNat)) :
    Facts w (.live o) c (commitTx c metas signers sPost) := by
  obtain ⟨dA, vA, hD, hDl, hVk, hBk, hV, hVi, hMint, hOwn, hDel, hBack, -, -⟩ := id hInv
  obtain ⟨dA', vA', hD', hDxl, hVk', hBk', hQm', hV', hVi', hMint', hOwn', hDel', hBack', hLed, hMono⟩ :=
    hDV dA vA hD hV hDl hVk hBk hVi hMint hOwn hDel hBack
  have checked (k : Pubkey) : DirtyOK w c (commitTx c metas signers sPost) k :=
    Classical.byCases (hDirty k) fun hd => dirtyUnchanged hInv (hOth k · hd) (hOthN k hd)
  unfold Facts
  simp only [TypedWorld.splBal, TypedWorld.vaultBal, acctOrEmpty_eq_of_lookup hV', acctOrEmpty_eq_of_lookup hV,
    acctOrEmpty_eq_of_lookup hD', acctOrEmpty_eq_of_lookup hD]
  exact ⟨⟨dA', vA', hD', hDxl, hVk', hBk', hV', hVi', hMint', hOwn', hDel', hBack',
      fun k => (checked k).mkt, fun k => (checked k).pfl⟩,
    ⟨fun _ h _ => Option.some.inj (hD.symm.trans h) ▸ ⟨dA', hD', hDxl, hQm', hVk'.trans hVk.symm⟩,
      fun k => (checked k).fmkt, fun k => (checked k).fret⟩, hLed, hMono⟩

def DexAccountPres (w : TypedWorld) (c post : AccountDb) : Prop :=
  ∀ dA, c.accts w.dexKey = some dA → IsDexAcct w.progId dA →
      (dexOf dA).vaultPda = w.vaultKey → DexBucketsConserved (dexOf dA) →
      ∃ dA', post.accts w.dexKey = some dA' ∧ IsDexAcct w.progId dA' ∧ (dexOf dA').vaultPda = w.vaultKey ∧
        DexBucketsConserved (dexOf dA') ∧ (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧
        (dexOf dA').vaultBalance = (dexOf dA).vaultBalance

def DexPresFields (d1 d2 : Dex) : Prop :=
  d1.magic = d2.magic ∧ d1.quoteMint = d2.quoteMint ∧ d1.vaultPda = d2.vaultPda ∧
    d1.vaultBalance = d2.vaultBalance ∧ (DexBucketsConserved d2 → DexBucketsConserved d1)

theorem stepFacts_of_avoid {W : UInt64 → Prop} (D : Pubkey → Prop)
    (hB : AgaveTxBounds c metas signers ix) (hInv : Inv w c)
    (hMem : MemStackOr (serializeTx c metas signers ix w.progId) sPost W) (hDisj : SlotsAvoid c metas signers D W)
    (hVault : ¬ D w.vaultKey) (hDex : D w.dexKey → DexAccountPres w c (commitTx c metas signers sPost))
    (hDirty : ∀ k, D k → DirtyOK w c (commitTx c metas signers sPost) k) :
    Facts w (.live o) c (commitTx c metas signers sPost) := by
  have clean := accountFrame_of_avoid hB hMem hDisj
  refine stepFacts_core hInv D clean.present clean.absent hDirty ?_
  intro d v hd hv hDl hPda hConserved hToken hMint hOwner hDelegate hBacked
  obtain ⟨d', hd', hDex', hPda', hConserved', hQuote, hBalance⟩ :=
    Classical.byCases hDex (fun hClean d hd hDex hPda hCons =>
      let ⟨d', hd', hO, hD⟩ := clean.present _ _ hClean hd
      let hR : dexOf d' = dexOf d := congrArg Dex.readBytes hD
      ⟨d', hd', ⟨hO.trans hDex.1, hD ▸ hDex.2.1, hR ▸ hDex.2.2⟩, hR ▸ hPda,
        hR ▸ hCons, congrArg Dex.quoteMint hR, congrArg Dex.vaultBalance hR⟩) d hd hDl hPda hConserved
  obtain ⟨v', hv', hOwner', hData⟩ := clean.present _ _ hVault hv
  obtain ⟨hToken', hMint', hOwner'', hDelegate', hAmount⟩ := token_eq_of_data_eq hOwner' hData
  exact ⟨d', v', hd', hDex', hPda', hConserved', hQuote, hv', hToken'.mpr hToken,
    hMint'.trans (hMint.trans hQuote.symm), hOwner''.trans hOwner, hDelegate'.trans hDelegate,
    by rwa [hBalance, hAmount], Nat.le_of_eq (by rw [hBalance, hAmount]),
    fun _ => Nat.le_of_eq (congrArg UInt64.toNat hAmount.symm)⟩

theorem stepFacts_dexMkt {b : TxSlotBundle c metas signers ix w.progId n} {i j : Fin n} {d m : ChainAcct}
    (hInv : Inv w c) (ni : b.nonDup i = true) (nj : b.nonDup j = true)
    (wi : metaIsWritable metas (b.key i) = true) (wj : metaIsWritable metas (b.key j) = true)
    (hd : c.accts (b.key i) = some d) (hm : c.accts (b.key j) = some m)
    (hDl : IsDexAcct w.progId d) (sm : m.data.size = Market.size.toNat)
    (hFrame : MemStackOr b.sPre sPost (fun x => inSpan (b.dataPtr i.val) Dex.size x ∨
      inSpan (b.dataPtr j.val) Market.size x))
    (hF : b.key i = w.dexKey → DexPresFields (Dex.read sPost (b.dataPtr i.val)) (dexOf d))
    (hMkt : ∀ m', (commitTx c metas signers sPost).accts (b.key j) = some m' → m'.owner = m.owner →
      m'.data.size = m.data.size → mktOf m' = Market.read sPost (b.dataPtr j.val) →
      DirtyOK w c (commitTx c metas signers sPost) (b.key j)) :
    Facts w (.live o) c (commitTx c metas signers sPost) := by
  have hDirty : MemStackOr b.sPre sPost (b.inDirtyDataSlots [i.val, j.val]) := hFrame.weaken fun _ hx =>
    hx.elim (in_slot_dirty ni (by simp) hd hDl.2.1) (in_slot_dirty nj (by simp) hm sm)
  obtain ⟨d', hd', hO, hS, -, hR⟩ := Dex.readBytes_commitTx b rfl hDirty ni hd (hDl.2.1 ▸ Nat.le_refl _) wi
  obtain ⟨m', hm', hO', hS', -, hR'⟩ := Market.readBytes_commitTx b rfl hDirty nj hm (sm ▸ Nat.le_refl _) wj
  have dex (key : w.dexKey = b.key i) : DexAccountPres w c (commitTx c metas signers sPost) :=
    fun old hOld _ hv hc => by
    cases (key ▸ hd).symm.trans hOld
    have f : DexPresFields (dexOf d') (dexOf d) := by
      change DexPresFields (Dex.readBytes d'.data) (dexOf d)
      rw [hR]
      exact hF key.symm
    exact ⟨d', key ▸ hd', ⟨hO.trans hDl.1, hS.trans hDl.2.1, f.1.trans hDl.2.2⟩,
      f.2.2.1.trans hv, f.2.2.2.2 hc, f.2.1, f.2.2.2.1⟩
  exact stepFacts_of_avoid (fun k => k = b.key i ∨ k = b.key j) b.hB hInv hDirty
    (SlotsAvoid.of_dirtyDataSlots (b := b) fun _ h => (List.mem_cons.mp h).imp (congrArg b.key ∘ Fin.ext)
      (congrArg b.key ∘ Fin.ext ∘ List.mem_singleton.mp))
    (fun h => h.elim (ne_vault hInv (acctOrEmpty_some_eq hd ▸ hDl.2.1 ▸ by decide))
      (ne_vault hInv (acctOrEmpty_some_eq hm ▸ sm ▸ by decide)))
    (fun h => h.elim dex (absurd · (ne_dex hInv (acctOrEmpty_some_eq hm ▸ sm ▸ by decide))))
    fun _ h => h.elim (· ▸ DirtyOK.sized hd hd' (hDl.2.1 ▸ by decide) (hS.trans hDl.2.1 ▸ by decide)
      (hS.trans hDl.2.1 ▸ by decide) (absurd · (not_retired (m := MAGIC_DEX) hDl.2.2))) (· ▸ hMkt m' hm' hO' hS' hR')

theorem slot_dirty {b : TxSlotBundle c metas signers ix p n} {i : Fin n} {a : ChainAcct} {sz : UInt64}
    {s t : SvmState} (nd : b.nonDup i = true) (h : c.accts (b.key i) = some a) (hs : a.data.size = sz.toNat)
    (hW : MemStackOr s t (inSpan (b.dataPtr i.val) sz)) : MemStackOr s t (b.inDirtyDataSlots [i.val]) :=
  hW.weaken fun _ => in_slot_dirty nd (List.mem_singleton_self _) h hs

private def MktKeep (m' m : Market) : Prop :=
  m'.dex = m.dex ∧ mktFrozenFields m' = mktFrozenFields m ∧ m'.magic = m.magic ∧ (MktGlobalInv m → MktGlobalInv m')

theorem updateOracle_default {w : TypedWorld} {c metas signers ix t}
    (hB : AgaveTxBounds c metas signers ix) (hInv : Inv w c)
    (hRun : LiveOp.updateOracle.handler ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () t) :
    Facts w (.live .updateOracle) c (commitTx c metas signers t) := by
  have eff := oracle_effect hB hRun
  obtain ⟨b, old, hOld, -⟩ := eff.1
  obtain ⟨hOwn, size, hMag, hWrt, hv, writes⟩ := eff.2 b old hOld
  have keepOf {pre post : Market} {s : SvmState} {ix : LeanSVM.ByteSlice}
      (r : AbstractCoreExactRules.OracleRules s ix pre post) : MktKeep post pre :=
    (congrArg (MktKeep post) (congrArg (fun m => { m with premiumEwma := pre.premiumEwma })
      r.2.2.2.2.2.2.2.2.2.2)).mp ⟨rfl, rfl, rfl, id⟩
  have keep := keepOf (TypedSimpleWire.oracleRules b hv hRun)
  have nd := b.allNonDup 0
  have hFrame := slot_dirty nd hOld size writes
  let wire : TxCommitAuto.ChainWireEnv c w.progId handleUpdateOracle metas signers ix 2 (commitTx c metas signers t) :=
    ⟨b.tx, t, hRun, rfl⟩
  have read := TxCommitAuto.commit_mem_to_acct wire ⟨hFrame⟩ (j := 0) nd (Or.inl hWrt)
  obtain rfl : b.tx.acct 0 = old := acct_eq b.tx hOld
  have fit := Nat.le_of_eq size.symm
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hMk, -⟩ := id hInv
  refine stepFacts_of_avoid (· = b.tx.key 0) b.tx.hB hInv hFrame
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) fun _ h => congrArg b.tx.key (Fin.ext (List.mem_singleton.mp h)))
    (ne_vault hInv (acctOrEmpty_some_eq hOld ▸ size ▸ by decide))
    (absurd · (ne_dex hInv (acctOrEmpty_some_eq hOld ▸ size ▸ by decide))) fun _ h => h ▸
      dirtyOK_market hOld (TxCommitAuto.commit_lookup wire nd hWrt) read.owner_eq read.data_size_eq
        ⟨hOwn, size, hMag⟩ ((congr (congrArg MktKeep (read.struct (svm_codec Market) fit))
          (Market.readBytes_eq_read_pre b.tx nd fit)).mpr keep) (hMk _ _ hOld ⟨hOwn, size, hMag⟩)

theorem createMarket_default {w : TypedWorld} {c metas signers ix t}
    (bounds : AgaveTxBounds c metas signers ix) (inv : Inv w c)
    (run : LiveOp.createMarket.handler ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () t) :
    Facts w (.live .createMarket) c (commitTx c metas signers t) := by
  obtain ⟨b, d, m, hd, hm, isDex, size, magic, wd, wm, frame, dex, _, vm, _⟩ := createMarket_effect bounds run
  obtain ⟨_, _, _, _, _, _, parse, rules⟩ := AbstractCoreExactRules.handleCreateMarket_birth_rules _ _ _
    (show 400 ≤ STACK_MEM_HI.toNat by decide) (Nat.le_refl _) run
  obtain ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.CreateMarketAccs.unpack_sound bounds parse
  exact stepFacts_dexMkt inv (b.allNonDup 0) (b.allNonDup 1) wd wm hd hm isDex size frame
    (fun _ => dex ▸ ⟨rfl, rfl, rfl, rfl, id⟩) fun _ hm' _ hS hR => DirtyOK.of_lookups hm hm' (fun _ _ => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, front, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
        -, status, long, short, -, -, -, -, -, -, -, -, ins, -⟩ := rules vm
      exact hR ▸ ⟨UInt64.le_of_eq long, UInt64.le_of_eq short, front, Or.inr ins, fun _ => ins,
        fun resolved => absurd (status.symm.trans resolved) (by decide)⟩)
      (absurd · (not_pfl (hS.trans size))) (fun h => absurd (h.2.2.symm.trans magic) (by decide))
      (absurd · (not_retired magic))

end StepCore
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractToken2022Simple."
end Percolator.Verify.AbstractToken2022Simple
