/-
  Percolator.Verify.PromiseCoreWaveHandlersSimple
  The `simple` field of the #200 G1 premise `WaveHandlers`.
  PROVED here:
  * `simpleOpsPres : SimpleOpsPres w` for every `TypedWorld`: the compiled handlers of opcodes 0 (`InitDex`),
    2 (`CreateMarket`), 4 (`UpdateOracle`), 5 (`InitPortfolio`), 14 (`StartWindDown`), 16 (`ResolveMarket`),
    19 (`CloseAccount`) and 22 (`SetPortfolioMatcher`) satisfy `HandlerPres`.
  * Each handler theorem `*_both` is a `HandlerBoth R`: `StepFacts`, `MktKept` for `opKept ix o`, and `R`
    between the typed records of every account that is a market before and after, projecting to `*_rel : HandlerRel`
    and `*_pres : HandlerKept`. `R` is `InsRel` (`AbstractKernelSpecs`) for seven opcodes and `ResolveRel` for
    opcode 16. Opcode 4 keeps `cumBadDebtPaid` and `buffer` (not oracle fields), opcode 16 keeps oracle fields
    and `cumBadDebtPaid` (not `buffer`), and the other six keep all of them (op 19 retires the closed market).

  ## 1. CPI-free lift and ops 14, 5, 22
  * `pres_of_cpiFree`: a handler that never invokes a CPI satisfies `HandlerBoth R` once its `StepBoth R` holds on
    the default-handler serialization, which is the one the `AbstractSimpleSpecs` effect theorems are stated on.
  * `stepFacts_of_avoid`, `stepFacts_slot`, `stepFacts_dexMkt`: `StepBoth R w F` for a run whose writes stay
    inside the data of one rewritten slot, or of a DEX slot and a market-sized slot, given `R` on the market.
  * `dirtyOK_market_upd`: `DirtyOK` for a market rewritten by a typed record update (from the kit `dirtyOK_market`).
  * `startWindDown_both` (op 14, `InsRel.setStatus` from `ACTIVE`), `initPortfolio_both` (op 5),
    `setPortfolioMatcher_both` (op 22).

  ## 2. Ops 19 and 0
  * `closeAccount_both` (op 19): the closed account is left retired (`MAGIC_CLOSED`), and the two lamport writes
    touch no other account's header or data.
  * `initDex_both` (op 0): the handler initializes a zero-magic DEX record, which is therefore not the tracked DEX,
    and a vault token account of at most 165 bytes that was empty before. The tracked DEX and vault are kept.
    Op 0 is the one simple handler that invokes CPIs, so its proof uses the `CpiPolicyAgave` and
    `Token2022NoOwnerEscalation` premises. Op 19 does not.

  ## 3. Ops 16, 4, 2 and `simpleOpsPres`
  * `resolveMarket_both` (op 16), from `sweep_keeps` of `PromiseCoreWaveHandlersTrade` (the resolved-dust sweep
    keeps the market invariant, the frozen fields and DEX bucket conservation, a zero `insFronted`, and `insurance`
    while an insurance authority is set) and `sweep_frame` (it writes only the DEX and market records).
    `ResolveRel`: the resolved market ends `RESOLVED` with `insFronted = 0`.
  * `updateOracle_both` (op 4), from `oracle_writes` (the handler writes only mark price, oracle slot, both `k`
    accumulators and the premium EWMA) and `oracle_keep`.
  * `createMarket_both` (op 2), from `createMarket_birth` (the new market has `adlShort = ADL_ONE`, `insFronted = 0`
    and `maxFrontBps ≤ BPS_DEN`).
  ASSUMED: nothing beyond the premises of `HandlerPres` itself.
  NOT PROVED: `TradeOpsPres w` (ops 10, 11, 12, 13, 17, 23), so no theorem here concludes `WaveHandlers`.
  `VaultOpsPres w` (ops 6, 7, 8, 9, 21, 24, 25) is proved in `PromiseCoreWaveHandlersVault`.
  `AbstractGovernanceSpecsCore` is imported only for its `cpi_free` tactic and `CpiHandlerFree` combinators.
  `simplePrivate%` (from `AbstractSimpleSpecs`) names the private `SimpleOps.checkFreshAccount`, so the engine can
  step through it by definition.
-/
import Percolator.Verify.PromiseCoreWaveHandlersTrade
import Percolator.Verify.AbstractGovernanceSpecsCore

namespace Percolator.Verify.PromiseCoreWaveHandlersSimple
open LeanSVM LeanSVM.Verify
open Percolator.Verify.TypedChainComposition Percolator.Verify.PromiseCoreWaveHandlers
open Percolator.Verify.AbstractSimpleSpecs Percolator.Verify.AbstractGovernanceSpecs
open LeanSVM.Verify.AgaveAuto
open Percolator.Core.Kernels.Specs (InsRel)
open Percolator.Verify.PromiseCoreWaveHandlersTrade (sweep_keeps)

/-! ## 1. CPI-free lift and ops 14, 5, 22 -/
theorem cpiFree_flat (pflData idx : UInt64) : CpiHandlerFree (Core.Kernels.checkAllLegsFlatLoop pflData idx) := by
  induction idx using Core.Kernels.checkAllLegsFlatLoop.induct pflData with
  | case1 _ done =>
    rw [Core.Kernels.checkAllLegsFlatLoop, dite_eq_left done]
    cpi_free
  | case2 _ more ih =>
    rw [Core.Kernels.checkAllLegsFlatLoop, dite_eq_right more]
    exact cpiFree_bind (by cpi_free) fun _ => cpiFree_bind (by cpi_free) fun _ => cpiFree_bind (by cpi_free) fun _ => ih
/-- `cpi_free`, descending by hand to the zeroing and leg-scan loops it has no rule for. -/
macro "cpi_free_loops" : tactic => `(tactic| repeat' first
  | exact (LinkedCpiAuto.SwapCpiFree.zeroWords _ _ _).to_cpiHandlerFree
  | exact cpiFree_flat _ _
  | cpi_free
  | apply cpiFree_bind | apply cpiFree_ite | apply cpiFree_dite | apply cpiFree_cond
  | (intro x
     cases x))
theorem commitAcctsGo_with_cpi (allMetas : List TxAccMeta) (allSpecs : List SerializedAccSpec) (sPost :
    SvmState) (h2 : VerifyCpiHandler) (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec) (acc : Pubkey →
    Option ChainAcct) : commitAcctsGo allMetas allSpecs { sPost with cpiHandler := h2 } idx ms ss acc =
      commitAcctsGo allMetas allSpecs sPost idx ms ss acc := by
  induction ms generalizing idx ss acc with
  | nil => rfl
  | cons m ms ih =>
    cases ss with
    | nil => rfl
    | cons spec ss =>
      unfold commitAcctsGo
      split
      · exact ih (idx + 1) ss _
      · exact ih (idx + 1) ss _
/-- A CPI-free handler obligation only needs the default-handler serialization. -/
theorem pres_of_cpiFree {R : Market → Market → Prop} {w : TypedWorld} {o : LiveOp}
    (hm : ∀ i, CpiHandlerFree (o.handler i)) (h : ∀ c metas signers ix t, AgaveTxBounds c metas signers ix →
      w.Inv c → o.handler ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () t →
      StepBoth R w (opKept ix o) o c (commitTx c metas signers t)) : HandlerBoth R w o := by
  intro c metas signers ix _ sPost hB hInv _ _ _ hRun _
  have same : commitTx c metas signers {sPost with cpiHandler := defaultCpiHandler} =
      commitTx c metas signers sPost := by
    unfold commitTx
    dsimp only
    congr 1
    exact commitAcctsGo_with_cpi _ _ sPost defaultCpiHandler _ _ _ _
  exact same ▸ h c metas signers ix _ hB hInv (hm ACC_MEM_LO defaultCpiHandler _ sPost () hRun)
section Serialization
variable {w : TypedWorld} {o : LiveOp} {c : AccountDb}
  {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {p : Pubkey} {n : Nat} {sPost : SvmState}
  {φ : Type} {F : Market → φ}
def DexAccountPres (w : TypedWorld) (c post : AccountDb) : Prop :=
  ∀ dA, c.accts w.dexKey = some dA → IsDexAcct w.progId dA →
      (dexOf dA).vaultPda = w.vaultKey → DexBucketsConserved (dexOf dA) →
      ∃ dA', post.accts w.dexKey = some dA' ∧
        IsDexAcct w.progId dA' ∧ (dexOf dA').vaultPda = w.vaultKey ∧
        DexBucketsConserved (dexOf dA') ∧
        (dexOf dA').quoteMint = (dexOf dA).quoteMint ∧
        (dexOf dA').vaultBalance = (dexOf dA).vaultBalance
def DexPresFields (d1 d2 : Dex) : Prop :=
  d1.magic = d2.magic ∧ d1.quoteMint = d2.quoteMint ∧
  d1.vaultPda = d2.vaultPda ∧ d1.vaultBalance = d2.vaultBalance ∧
  (DexBucketsConserved d2 → DexBucketsConserved d1)
theorem dexAccountPres_of_frame {w : TypedWorld} {c post : AccountDb} {dirty : Pubkey → Prop} (h :
    AccountFrame c post dirty) (hClean : ¬ dirty w.dexKey) : DexAccountPres w c post := by
  intro d hd hDex hPda hConserved
  obtain ⟨d', hd', hOwner, hData, -⟩ := h.present _ _ hClean hd
  have hRead : dexOf d' = dexOf d := congrArg Dex.readBytes hData
  exact ⟨d', hd', ⟨hOwner.trans hDex.1, hData ▸ hDex.2.1, hRead ▸ hDex.2.2⟩, hRead ▸ hPda,
    hRead ▸ hConserved, congrArg Dex.quoteMint hRead, congrArg Dex.vaultBalance hRead⟩
theorem dexAccountPres_of {w : TypedWorld} {c post : AccountDb} {d d' : ChainAcct} (hd : c.accts w.dexKey =
    some d) (hd' : post.accts w.dexKey = some d') (hIs : IsDexAcct w.progId d') (hF : DexPresFields (dexOf d') (dexOf
    d)) : DexAccountPres w c post := by
  intro old hOld _ hv hc
  cases hd.symm.trans hOld
  exact ⟨d', hd', hIs, hF.2.2.1.trans hv, hF.2.2.2.2 hc, hF.2.1, hF.2.2.2.1⟩
/-- `StepBoth` for a commit whose writes `W` avoid every slot outside the dirty keys `D`. -/
theorem stepFacts_of_avoid {W : UInt64 → Prop} (D : Pubkey → Prop) (hB : AgaveTxBounds c metas signers ix)
    (hInv : w.Inv c) (hMem : MemStackOr (serializeTx c metas signers ix w.progId) sPost W)
    (hDisj : SlotsAvoid c metas signers D W) (hVault : ¬ D w.vaultKey)
    (hDex : D w.dexKey → DexAccountPres w c (commitTx c metas signers sPost))
    (hDirty : ∀ k, D k → DirtyOK w F c (commitTx c metas signers sPost) k)
    {R : Market → Market → Prop} (hR : ∀ M, R M M)
    (hRel : ∀ k, D k → ∀ a a', c.accts k = some a → (commitTx c metas signers sPost).accts k = some a' →
      IsMktAcct w.progId a → IsMktAcct w.progId a' → R (mktOf a) (mktOf a')) :
    StepBoth R w F o c (commitTx c metas signers sPost) := by
  have clean : AccountFrame c (commitTx c metas signers sPost) D := by svm_agave_close
  have keep : ∀ k a, ¬ D k → c.accts k = some a → ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧
      a'.owner = a.owner ∧ a'.data = a.data :=
    fun k a nk old => (clean.present k a nk old).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩
  refine ⟨stepFacts_core hInv D keep clean.absent hDirty ?_, .of_dirty hR D keep hRel⟩
  intro d v hd hv hDl hPda hConserved hToken hMint hOwner hDelegate hClose hBacked
  obtain ⟨d', hd', hDex', hPda', hConserved', hQuote, hBalance⟩ :=
    Classical.byCases hDex (dexAccountPres_of_frame clean) d hd hDl hPda hConserved
  obtain ⟨v', hv', hOwner', hData, -⟩ := clean.present _ _ hVault hv
  obtain ⟨hToken', hMint', hOwner'', hDelegate', hAmount, hClose'⟩ := spl_eq_of_data_eq hOwner' hData
  exact ⟨d', v', hd', hDex', hPda', hConserved', hQuote, hv', hToken'.mpr hToken,
    hMint'.trans (hMint.trans hQuote.symm), hOwner''.trans hOwner, hDelegate'.trans hDelegate, hClose'.trans hClose,
    by rwa [hBalance, hAmount], Nat.le_of_eq (by rw [hBalance, hAmount]),
    fun _ => Nat.le_of_eq (congrArg UInt64.toNat hAmount.symm)⟩
theorem ne_dex {w : TypedWorld} {c : AccountDb} {k : Pubkey} (hInv : w.Inv c)
    (hD : (c.acctOrEmpty k).data.size ≠ Dex.size.toNat) : w.dexKey ≠ k := by
  obtain ⟨dA, -, hdA, hDl, -⟩ := id hInv
  rintro rfl
  exact hD ((congrArg (·.data.size) (acctOrEmpty_eq_of_lookup hdA)).trans hDl.2.1)
theorem ne_vault {w : TypedWorld} {c : AccountDb} {k : Pubkey} (hInv : w.Inv c)
    (hV : (c.acctOrEmpty k).data.size ≠ 165) : w.vaultKey ≠ k := by
  obtain ⟨-, vA, -, -, -, -, hvA, hVi, -⟩ := id hInv
  rintro rfl
  exact hV ((congrArg (·.data.size) (acctOrEmpty_eq_of_lookup hvA)).trans hVi.2.1)
theorem stepFacts_slot {b : TxSlotBundle c metas signers ix w.progId n} {i : Fin n} {old : ChainAcct}
    {sz : UInt64} (hInv : w.Inv c) (hold : c.accts (b.key i) = some old) (hSz : old.data.size = sz.toNat)
    (hFrame : MemStackOr b.sPre sPost (b.inDirtyDataSlots [i.val]))
    (hDirty : DirtyOK w F c (commitTx c metas signers sPost) (b.key i)) {R : Market → Market → Prop}
    (hR : ∀ M, R M M)
    (hRel : ∀ a', (commitTx c metas signers sPost).accts (b.key i) = some a' → IsMktAcct w.progId old →
      R (mktOf old) (mktOf a')) (hD : sz.toNat ≠ Dex.size.toNat := by decide)
    (hV : sz.toNat ≠ 165 := by decide) : StepBoth R w F o c (commitTx c metas signers sPost) :=
  stepFacts_of_avoid (· = b.key i) b.hB hInv hFrame
    (SlotsAvoid.of_dirtyDataSlots (b := b) fun _ h => congrArg b.key (Fin.ext (List.mem_singleton.mp h)))
    (ne_vault hInv (acctOrEmpty_eq_of_lookup hold ▸ hSz ▸ hV))
    (absurd · (ne_dex hInv (acctOrEmpty_eq_of_lookup hold ▸ hSz ▸ hD))) (fun _ h => h ▸ hDirty) hR
    fun _ h a a' ha ha' isA _ => by
      subst h
      cases Option.some.inj (hold.symm.trans ha)
      exact hRel a' ha' isA
/-- The dex slot `i` (fields kept) and a market-sized slot `j`, both rewritten in place. -/
theorem stepFacts_dexMkt {b : TxSlotBundle c metas
    signers ix w.progId n} {i j : Fin n} {d m : ChainAcct} (hInv : w.Inv c) (ni : b.nonDup i = true) (nj : b.nonDup j
    = true) (wi : metaIsWritable metas (b.key i) = true) (wj : metaIsWritable metas (b.key j) = true) (hd : c.accts
    (b.key i) = some d) (hm : c.accts (b.key j) = some m) (hDl : IsDexAcct w.progId d) (sm : m.data.size =
    Market.size.toNat) (hFrame : MemStackOr b.sPre sPost (fun x => inSpan (b.dataPtr i.val) Dex.size x ∨ inSpan
    (b.dataPtr j.val) Market.size x))
    (hF : b.key i = w.dexKey → DexPresFields (Dex.read sPost (b.dataPtr i.val)) (dexOf d)) (hMkt : ∀ m',
    (commitTx c metas signers sPost).accts (b.key j) = some m' → m'.owner = m.owner → m'.data.size = m.data.size →
    mktOf m' = Market.read sPost (b.dataPtr j.val) → DirtyOK w F c (commitTx c metas signers sPost) (b.key j))
    {R : Market → Market → Prop} (hRefl : ∀ M, R M M)
    (hRel : IsMktAcct w.progId m → R (mktOf m) (Market.read sPost (b.dataPtr j.val))) :
    StepBoth R w F o c (commitTx c metas signers sPost) := by
  have hDirty : MemStackOr b.sPre sPost (b.inDirtyDataSlots [i.val, j.val]) := hFrame.weaken fun _ hx =>
    hx.elim (slotDirty b ni (by simp) (acctFit b hd hDl.2.1)) (slotDirty b nj (by simp) (acctFit b hm sm))
  obtain ⟨d', hd', hO, hS, -, hR⟩ := Dex.readBytes_commitTx b rfl hDirty ni hd (hDl.2.1 ▸ Nat.le_refl _) wi
  obtain ⟨m', hm', hO', hS', -, hR'⟩ := Market.readBytes_commitTx b rfl hDirty nj hm (sm ▸ Nat.le_refl _) wj
  have dex (key : w.dexKey = b.key i) : DexAccountPres w c (commitTx c metas signers sPost) := by
    have fields : DexPresFields (dexOf d') (dexOf d) := by
      change DexPresFields (Dex.readBytes d'.data) (dexOf d)
      rw [hR]
      exact hF key.symm
    exact dexAccountPres_of (key ▸ hd) (key ▸ hd') ⟨hO.trans hDl.1, hS.trans hDl.2.1, fields.1.trans hDl.2.2⟩ fields
  exact stepFacts_of_avoid (fun k => k = b.key i ∨ k = b.key j) b.hB hInv hDirty
    (SlotsAvoid.of_dirtyDataSlots (b := b) fun _ h => (List.mem_cons.mp h).imp (congrArg b.key ∘ Fin.ext)
      (congrArg b.key ∘ Fin.ext ∘ List.mem_singleton.mp))
    (fun h => h.elim (ne_vault hInv (acctOrEmpty_eq_of_lookup hd ▸ hDl.2.1 ▸ by decide))
      (ne_vault hInv (acctOrEmpty_eq_of_lookup hm ▸ sm ▸ by decide)))
    (fun h => h.elim dex
      (absurd · (ne_dex hInv (acctOrEmpty_eq_of_lookup hm ▸ sm ▸ by decide))))
    (fun _ h => h.elim (· ▸ DirtyOK.sized hd hd' (hDl.2.1 ▸ by decide) (hS.trans hDl.2.1 ▸ by decide)
      (hS.trans hDl.2.1 ▸ by decide) (absurd · (not_retired (m := MAGIC_DEX) hDl.2.2))) (· ▸ hMkt m' hm' hO' hS' hR'))
    hRefl fun k h a a' ha ha' isA _ => by
      rcases h with rfl | rfl
      · cases Option.some.inj (hd.symm.trans ha)
        exact absurd (hDl.2.1.symm.trans isA.2.1) (by decide)
      · cases Option.some.inj (hm.symm.trans ha)
        cases Option.some.inj (hm'.symm.trans ha')
        exact (show mktOf m' = _ from hR') ▸ hRel isA
theorem slot_dirty {b : TxSlotBundle c metas signers ix p n} {i : Fin n} {a :
    ChainAcct} {sz : UInt64} {s t : SvmState} (nd : b.nonDup i = true) (h : c.accts (b.key i) = some a) (hs :
    a.data.size = sz.toNat) (hW : MemStackOr s t (inSpan (b.dataPtr i.val) sz)) : MemStackOr s t (b.inDirtyDataSlots
    [i.val]) :=
  hW.weaken fun _ => slotDirty b nd (List.mem_singleton_self _) (acctFit b h hs)
/-! ### Ops 14, 5, 22 (`startWindDown`, `initPortfolio`, `setPortfolioMatcher`) -/
/-- Market state slot rewritten by a typed record update `au` that keeps DEX link, frozen fields, magic and inv. -/
theorem dirtyOK_market_upd {w : TypedWorld} {c c' : AccountDb} {k : Pubkey} {pre post : ChainAcct} (hInv : w.Inv c)
    {φ : Type} {F : Market → φ}
    (hPre : c.accts k = some pre) (hPost : c'.accts k = some post) (hO : post.owner = pre.owner)
    (hsz : post.data.size = pre.data.size) (hOwn : pre.owner = w.progId) (hSize : pre.data.size = Market.size.toNat)
    (hMag : byteArrayReadU32 pre.data 0 = MAGIC_MARKET) {au : Market → Market}
    (hAu : ∀ m, MktKeep F (au m) m)
    (har : Market.readBytes post.data = au (Market.readBytes pre.data)) : DirtyOK w F c c' k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hMk, _⟩ := id hInv
  have hIs : IsMktAcct w.progId pre := ⟨hOwn, hSize, hMag⟩
  have hm : mktOf post = au (mktOf pre) := har
  exact dirtyOK_market hPre hPost hO hsz hIs (hm ▸ hAu (mktOf pre)) (hMk k pre hPre hIs)
theorem startWindDown_both (w : TypedWorld) : HandlerBoth InsRel w .startWindDown :=
  pres_of_cpiFree (fun _ => by cpi_free_loops) fun _ _ _ _ _ hB hInv hRun => by
    obtain ⟨b, act, -, ⟨a, ha, hO, hS, hR⟩, -⟩ := (startWindDown_effect hB hRun).1
    exact stepFacts_slot hInv b.mkt_some b.mkt_size
      (slot_dirty (b.allNonDup 0) b.mkt_some b.mkt_size ((startWindDown_effect hB hRun).2 b))
      (dirtyOK_market_upd hInv b.mkt_some ha (hO.trans b.mkt_owner.symm) (hS.trans b.mkt_size.symm)
        b.mkt_owner b.mkt_size b.mkt_magic (au := ({· with status := STATUS_WINDDOWN})) (fun _ =>
          ⟨rfl, rfl, rfl, fun h =>
          ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun hs =>
            absurd hs (by decide : STATUS_WINDDOWN ≠ STATUS_RESOLVED)⟩, rfl⟩) hR) (fun _ => .refl) fun a' ha' _ => by
      cases Option.some.inj (ha.symm.trans ha')
      exact (show mktOf a = _ from hR) ▸ .setStatus (fun e => absurd (act.symm.trans e) (by decide)) (by decide)
theorem initPortfolio_both (w : TypedWorld) : HandlerBoth InsRel w .initPortfolio :=
  pres_of_cpiFree (fun _ => by cpi_free_loops) fun _ _ _ _ _ hB hInv hRun => by
    obtain ⟨b, _, ⟨aPost, haPost, _, hSz, hHdr, hLegs⟩, _⟩ := (initPortfolio_effect hB hRun).1
    obtain ⟨old, hold, hOldSz, hMag0, hMem⟩ := (initPortfolio_effect hB hRun).2 b
    refine stepFacts_slot hInv hold hOldSz (slot_dirty (b.allNonDup 1) hold hOldSz hMem)
      (DirtyOK.of_lookups hold haPost (absurd · (not_mkt hSz)) (fun _ _ => ?_) (absurd · (not_mkt hOldSz))
        (absurd · (not_retired hMag0))) (fun _ => .refl) fun _ _ isA => absurd isA (not_mkt hOldSz)
    unfold PflMmExact TypedChainComposition.legSum pflOf legOf
    rw [hHdr]
    refine (List.sum_eq_zero_iff_forall_eq_nat.mpr fun x hx => ?_).symm
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    rw [hLegs j (List.mem_range.mp hj)]
    rfl
theorem setPortfolioMatcher_both (w : TypedWorld) : HandlerBoth InsRel w .setPortfolioMatcher :=
  pres_of_cpiFree (fun _ => by cpi_free_loops) fun _ metas _ _ _ hB hInv hRun => by
    obtain ⟨b, old, hold, _, _, aPost, haPost, _, hSz, hHdrPost, hSlotsPost, _⟩ :=
      (setPortfolioMatcher_effect hB hRun).1
    obtain ⟨old', hold', hOwn, hOldSz, hMag, hMem⟩ := (setPortfolioMatcher_effect hB hRun).2 b
    cases hold.symm.trans hold'
    refine stepFacts_slot hInv hold hOldSz (slot_dirty (b.allNonDup 0) hold hOldSz hMem) ?_ (fun _ => .refl)
      fun _ _ isA => absurd isA (not_mkt hOldSz)
    have size := hOldSz.trans (congrArg UInt64.toNat portfolioLayout_totalSize)
    apply dirtyOK_portfolio_upd hInv hold haPost (hSz.trans size.symm) hOwn size hMag
      (au := fun f => {f with matcherCtx := (metas[2]?).map TxAccMeta.key |>.getD Pubkey.zero})
      (fun _ => ⟨rfl, rfl⟩) hHdrPost
    intro j hj
    have bound : j < portfolioLayout.count.toNat := hj
    rw [← portfolioLayout.slotListBytes_getElem aPost.data bound,
      ← portfolioLayout.slotListBytes_getElem old.data bound]
    simp only [hSlotsPost]
end Serialization

/-! ## 2. Ops 19 and 0 -/
open Percolator.TypedAccounts
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.FrameAuto

section Serialization
variable {w : TypedWorld} {c : AccountDb}
  {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {p : Pubkey}
  {n k : Nat} {sPost t : SvmState} {φ : Type} {F : Market → φ}
theorem lamports_disj_inSlotHeaderOrData (b : TxSlotBundle c metas signers ix p k) {i
    : Fin k} (ndi : b.nonDup i = true) (j : Nat) (hj : j < metas.length) (hndj : ((txAccSpecs c metas signers)[j]'(by
    rw [txAccSpecs_length]
    exact hj)).isDup = false) : ∀ x : UInt64, inSlotHeaderOrData (accPtr ACC_MEM_LO
    (txAccSpecs c metas signers) j) (c.acctOrEmpty (metas[j]'hj).key).data.size x → ¬ inSpan (b.slotPtr i.val +
    ABI.accLamportsOffset) 8 x := by
  intro x hx hLam
  have hIi := serializeTx_slot_info c metas signers ix p b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i ndi)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : (80 : UInt64).toNat = 80 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  unfold inSpan TxSlotBundle.slotPtr TxSlotBundle.specs at hLam
  rw [u64_add_toNat_noWrap (by omega)] at hLam
  by_cases hEq : i.val = j
  · subst hEq
    unfold inSlotHeaderOrData inSpanNat AccountView.dataPtr at hx
    rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)] at hx
    omega
  · have hFullJ := inSlotHeaderOrData_sub_inSlotFull (serializeTx_slot_info c metas signers ix p b.hB hj hndj).2.1 hx
    unfold inSlotFull inSpanNat at hFullJ
    rcases serializeTx_nonDup_disj_slots c metas signers ix p b.hB
      (Nat.lt_of_lt_of_le i.isLt b.hLen) hj hEq (b.hNonDup i ndi) hndj with h | h
    · omega
    · omega
theorem lamports_avoid (b : TxSlotBundle c metas signers ix p n)
    {i : Fin n} (canonical : b.nonDup i = true) {D : Pubkey → Prop} :
    SlotsAvoid c metas signers D (inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8) :=
  fun j hj nd _ => lamports_disj_inSlotHeaderOrData b canonical j hj nd
theorem closeAndCommit (b : Percolator.Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix w.progId)
    (hInv : w.Inv c) (hWrt : metaIsWritable metas b.accKey = true)
    (wj : metaIsWritable metas (b.tx.key b.destCanon) = true) (ne : b.accKey ≠ b.destKey)
    (hOwnPre : (b.tx.acct 0).owner = w.progId) (closeSize : UInt64)
    (hSzVal : b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = closeSize)
    (size : closeSize = PflOff.size ∨ closeSize = Market.size)
    (hRun : closeProgram b.tx 0 b.destCanon closeSize b.tx.sPre = .ok () t) :
    StepBoth InsRel w F .closeAccount c (commitTx c metas signers t) := by
  have fit4 : 4 ≤ closeSize.toNat := size.elim (· ▸ by decide) (· ▸ by decide)
  have ni : b.tx.nonDup 0 = true := b.acc_nonDup
  have nj := b.dest_canon_nonDup
  have info := AgaveAuto.readAccDataLen_of_dataFrame (b := b.tx) (i := 0) (dirty := [])
    (s := b.tx.sPre) (MemStackOr.refl _ _) ni
  change (b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset)).toNat = _ at info
  rw [hSzVal] at info
  have hs : (b.tx.acct 0).data.size = closeSize.toNat := info.symm
  have hold : c.accts b.accKey = some (b.tx.acct 0) :=
    AbstractVaultSpecs.present_of_data_size_pos (show 0 < (b.tx.acct 0).data.size by omega)
  have distinct : (0 : Fin 3) ≠ b.destCanon := fun eq => ne ((congrArg b.tx.key eq).trans b.dest_canon_key)
  obtain ⟨_, mid, hFr0, hLam, magic⟩ := closeTail b.tx ni nj distinct hWrt wj hSzVal
    (Nat.le_of_eq hs.symm) fit4 b.dest_canon_key hRun
  have h4 : 4 ≤ (b.tx.acct 0).data.size := hs ▸ fit4
  have slot := b.tx.slot_info ni
  have keep {x} (hx : inSlotHeaderOrData (b.tx.slotPtr 0) (b.tx.acct 0).data.size x) : t.mem x = mid.mem x := by
    have lo := inSlotHeaderOrData_ge_accLo slot.1 slot.2.1 hx
    have sep {j : Fin 3} (hj : b.tx.nonDup j = true) := lamports_avoid b.tx hj (D := fun _ => False)
      (0 : Fin 3).val (Nat.lt_of_lt_of_le (0 : Fin 3).isLt b.tx.hLen) (b.tx.hNonDup 0 ni) id x hx
    exact hLam x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) lo), not_or.mpr ⟨sep nj, sep ni⟩⟩)
  have head := b.tx.hdr_unchanged_of_inDirtyDataSlots hFr0 ni
  have valid := FrameAuto.slot_spanValid (slot_base_span (b := b.tx) (i := 0) (w := 88)
    (by simp [slotSize, ABI.maxPermittedDataIncrease])) ni
  have hm := (readU32_eq_of_memEqRange (a := b.tx.dataPtr 0) (s1 := t) (s2 := mid)
    (Nat.le_trans (Nat.add_le_add_left fit4 _) (Nat.le_of_lt (b.tx.slot_dataSpanValid_of_eq ni hSzVal).2))
    (fun x hx => keep (.inr (.inr ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left h4 _)⟩)))).trans magic
  have hCase := size.imp (fun pf => hs.trans (congrArg UInt64.toNat pf)) (fun pf => hs.trans (congrArg UInt64.toNat pf))
  obtain ⟨aPost, haPost, hPostOwn, hPostSz, -, -, -, hPostU32, -⟩ := b.tx.commitTx_dirty_readback _
    (i := 0) ni hold hWrt (fun x hx => (keep (.inl hx)).trans ((head.subspan valid (off := 40) (subSz := 32)
      (by decide) x hx).symm)) fun x hx => (keep (.inr (.inl hx))).trans
        ((head.subspan valid (off := 80) (subSz := 8) (by decide) x hx).symm)
  have hRet : IsRetiredAcct w.progId aPost := ⟨hPostOwn.trans hOwnPre, hPostSz ▸ h4, by
    rw [hPostU32 0 h4, show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0]
    exact hm⟩
  exact stepFacts_of_avoid (· = b.accKey) b.tx.hB hInv (hFr0.trans_union hLam)
    ((SlotsAvoid.of_dirtyDataSlots (b := b.tx) (dirty := (· = b.accKey)) (slots := [0]) fun _ h =>
      congrArg b.tx.key (Fin.ext (List.mem_singleton.mp h))).union
      ((lamports_avoid b.tx b.dest_canon_nonDup).union (lamports_avoid b.tx b.acc_nonDup)))
    (ne_vault hInv (hCase.elim (· ▸ by decide) (· ▸ by decide)))
    (absurd · (ne_dex hInv (hCase.elim (· ▸ by decide) (· ▸ by decide))))
    (fun _ h => h ▸
      DirtyOK.of_lookups hold haPost (fun h => absurd (h.2.2.symm.trans hRet.2.2) (by decide))
        (fun h => absurd (h.2.2.symm.trans hRet.2.2) (by decide)) (fun _ => Or.inr hRet) fun _ => hRet)
    (fun _ => .refl) fun _ h _ a' _ ha' _ isA' => by
      subst h
      cases Option.some.inj (haPost.symm.trans ha')
      exact absurd (isA'.2.2.symm.trans hRet.2.2) (by decide)
theorem closeAccount_both (w : TypedWorld) : HandlerBoth InsRel w .closeAccount :=
  pres_of_cpiFree (fun _ => by cpi_free_loops) fun _ _ _ _ _ bounds hInv run => by
    obtain ⟨b, _, ne, _, wi, wj, own, sz, kind, len, _, tail⟩ := closeAccount_effect bounds run
    exact closeAndCommit b hInv wi wj ne own sz len kind tail
/-! ### Op 0 (`initDex`) -/
theorem withinSlot_full {b : TxSlotBundle c metas signers ix p n} {i : Fin n} {base
    size x : Ptr} (h : WithinSlot b i base size) (hx : inSpan base size x) : inSlotFull (b.slotPtr i.val) (b.acct
    i).data.size x := by
  unfold WithinSlot slotSize inSpan inSlotFull inSpanNat at *
  omega
theorem cpiFree_unpack_initDex (i : Ptr) : CpiHandlerFree (Lifecycle.InitDexAccs.unpack i) := by
  cpi_free_loops
theorem fresh_vault_dirty {w : TypedWorld} {c post : AccountDb} {key : Pubkey} {token : ChainAcct}
    (oldEmpty : ∀ a, c.accts key = some a → a.data.size = 0)
    (lookup : post.accts key = some token) (size : token.data.size ≤ 165) : DirtyOK w F c post key where
  mkt _ h hm _ := absurd (Option.some.inj (lookup.symm.trans h) ▸ hm.2.1)
    (Nat.ne_of_lt (Nat.lt_of_le_of_lt size (by decide)))
  pfl _ h hp _ := absurd (Option.some.inj (lookup.symm.trans h) ▸ hp.2.1)
    (Nat.ne_of_lt (Nat.lt_of_le_of_lt size (by decide)))
  fmkt a h hm _ := absurd hm (not_mkt (sz := 0) (oldEmpty a h))
  fret a h hr := absurd (oldEmpty a h ▸ hr.2.1) (by decide)
  keep a h hm := absurd hm (not_mkt (sz := 0) (oldEmpty a h))
theorem pre_ok {α : Type} {m : SolanaM α} (hf : CpiHandlerFree m) {c metas signers ix p hCpi} {a : α}
    (h : m (serializeTxWithCpi c metas signers ix p hCpi) = .ok a (serializeTxWithCpi c metas signers ix p hCpi)) :
    m (serializeTx c metas signers ix p) = .ok a (serializeTx c metas signers ix p) :=
  hf defaultCpiHandler _ _ _ h
local notation "vaultW " b:max => fun x : Ptr => inSpan (TxSlotBundle.slotPtr b 1 + ABI.accLamportsOffset) 8 x ∨
  TxSlotBundle.inDirtySlots b [3] x
theorem initDex_finish (b : Lifecycle.InitDexAccs.Bundle c metas signers ix w.progId) (hInv : w.Inv c)
    {old : ChainAcct} (hd : c.accts b.dexKey = some old) (sd : old.data.size = Dex.size.toNat)
    (oldMagic : byteArrayReadU32 old.data 0 = 0) (hWrtD : metaIsWritable metas b.dexKey = true)
    (hWrtV : metaIsWritable metas b.vaultPdaKey = true) (vaultSize : (b.tx.acct 3).data.size = 0)
    {s4 : SvmState} (len : s4.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) ≤ 165)
    (W4 : MemStackOr b.tx.sPre s4 (vaultW b.tx)) (header : AccMemUnchanged b.tx.sPre s4 (b.tx.slotPtr 0) 88)
    (tail : MemStackOr s4 sPost (inSpan (AccountView.dataPtr (b.tx.slotPtr 0)) Dex.size)) :
    StepBoth InsRel w F .initDex c (commitTx c metas signers sPost) := by
  have nd := b.allNonDup
  have tailHead : AccMemUnchanged s4 sPost (b.tx.slotPtr 0) 88 := by
    apply tail.accMemUnchanged ((WireAuto.CpiBufAuto.inAccMem_slot (nd 0)).spanValid (by
      change 88 ≤ 88 + _ + _
      omega))
    intro x hx hit
    exact (Nat.not_le_of_lt hx.2) (dataPtr_toNat_of_lt (FrameAuto.header_end_lt (b := b.tx) (nd 0)) ▸ hit.1)
  have read : SlotReadback b.tx sPost 0 := (readback_of_header (i := 0) ⟨nd 0, hWrtD⟩
    (header.trans tailHead)).1
  have full := (slot_dirty (nd 0) hd sd tail).weaken fun _ => b.tx.inDirtyDataSlots_sub_inDirtySlots
  have tailVault := (b.tx.slot_unchanged_of_memStackOr full (nd 3) (by decide)).1
  have same := tailVault.readU64 (off := ABI.accDataLenOffset) (b.tx.slot_spanValid (nd 3)).2
    (vaultSize ▸ by decide)
  have hDLPostV : sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) ≤ 165 := same.symm ▸ len
  have hFrame := (W4.trans tail).weaken (w2 := fun x => inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
    inSpan b.dexData Dex.size x ∨ b.tx.inDirtySlots [3] x) fun _ hx => hx.elim (Or.imp_right Or.inr) (Or.inr ∘ Or.inl)
  let v : Fin 6 := 3
  have hdPostSz := read.data_size_eq.trans (congrArg (·.data.size) (accountEq b.tx hd))
  have hvPost : (commitTx c metas signers sPost).accts b.vaultPdaKey = some (readChainAcctFromSlot sPost
      b.vaultPdaKey (b.tx.slotPtr 3) (b.tx.acct v).executable) :=
    commitTx_writable_at_slot c metas signers sPost hWrtV (Nat.lt_of_lt_of_le v.isLt b.tx.hLen) rfl
      (b.tx.hNonDup v (nd v))
  have hvPostSz : (readChainAcctFromSlot sPost b.vaultPdaKey (b.tx.slotPtr 3)
      (b.tx.acct v).executable).data.size ≤ 165 := by
    rw [readChainAcctFromSlot_size]
    exact UInt64.le_iff_toNat_le.mp hDLPostV
  have hv0 {a} (h : c.accts b.vaultPdaKey = some a) : a.data.size = (0 : UInt64).toNat :=
    accountEq b.tx (i := v) h ▸ vaultSize
  have hDNeDex : w.dexKey ≠ b.dexKey := by
    obtain ⟨_, -, hdA, hDl, -⟩ := id hInv
    exact fun e => absurd (((Option.some.inj ((e ▸ hdA).symm.trans hd)) ▸ hDl.2.2).symm.trans oldMagic) (by decide)
  let dirty : Pubkey → Prop := fun k => k = b.dexKey ∨ k = b.vaultPdaKey
  have avoidDex : SlotsAvoid c metas signers dirty (inSpan b.dexData Dex.size) :=
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0])
      (fun i hi => Or.inl (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi))))).mono
      fun _ hx => slotDirty b.tx (nd 0) (List.mem_singleton_self 0) (acctFit b.tx hd sd) hx
  have avoidVaultDirty : SlotsAvoid c metas signers dirty (b.tx.inDirtySlots [3]) :=
    SlotsAvoid.of_dirtySlots (b := b.tx) fun i hi => Or.inr (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))
  have dex : DirtyOK w F c (commitTx c metas signers sPost) b.dexKey :=
    DirtyOK.sized hd read.lookup (sd ▸ by decide) (hdPostSz.trans sd ▸ by decide) (hdPostSz.trans sd ▸ by decide)
      (absurd · (not_retired oldMagic))
  have vault : DirtyOK w F c (commitTx c metas signers sPost) b.vaultPdaKey :=
    fresh_vault_dirty (fun _ h => hv0 h) hvPost hvPostSz
  have hvD := ne_vault hInv (show (b.tx.acct 0).data.size ≠ 165 from (accountEq b.tx hd ▸ sd) ▸ by decide)
  have hvV := ne_vault hInv (show (b.tx.acct v).data.size ≠ 165 from vaultSize ▸ by decide)
  have hdV := ne_dex hInv (show (b.tx.acct v).data.size ≠ Dex.size.toNat from vaultSize ▸ by decide)
  refine stepFacts_of_avoid (o := .initDex) dirty b.tx.hB hInv hFrame
    (AgaveAuto.SlotsAvoid.union (lamports_avoid b.tx (nd 1)) (avoidDex.union avoidVaultDirty))
    (fun h => h.elim hvD hvV) (fun h => h.elim (absurd · hDNeDex) (absurd · hdV))
    (fun _ h => h.elim (· ▸ dex) (· ▸ vault)) (fun _ => .refl) fun _ h a _ ha _ isA _ => ?_
  rcases h with rfl | rfl
  · exact absurd (isA.2.2.symm.trans (Option.some.inj (hd.symm.trans ha) ▸ oldMagic)) (by decide)
  · exact absurd ((hv0 ha).symm.trans isA.2.1) (by decide)
theorem initDex_both (w : TypedWorld) : HandlerBoth InsRel w .initDex := by
  intro c metas signers ix hCpi sPost hB hInv hPol h22 _ hRun _
  obtain ⟨b, _, _, _, old, s4, hd, sd, magic, wd, wv, vsz, len, frame, header, tail⟩ :=
    initDex_effect hB hPol (Or.inr h22) (pre_ok (cpiFree_unpack_initDex _)) hRun
  have nd := b.allNonDup
  have inside : WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
    slot_subspan (nd 3) (by simp [slotSize, ABI.accOwnerOffset, ABI.maxPermittedDataIncrease])
  exact initDex_finish b hInv hd sd magic wd wv vsz len
    (frame.weaken fun _ => Or.imp_right fun hit => ⟨3, by decide, nd 3, withinSlot_full inside hit⟩) header tail

end Serialization

/-! ## 3. Ops 16, 4, 2 and `simpleOpsPres` -/
open Percolator.Core.SimpleOps LeanSVM.Verify.SymExec
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs LeanSVM.Verify.MathSpecs

local instance (b n : UInt64) : Decidable (SpanValid b n) := inferInstanceAs (Decidable (_ ∧ _))
local instance (a n b k : UInt64) : Decidable (spansDisjoint a n b k) := inferInstanceAs (Decidable (_ ∨ _))
/-- The sweep writes only inside the DEX and market records: two runs of `sweep_keeps` over disjoint dummy
    portfolio spans below the account region leave no other byte in both walls. -/
theorem sweep_frame {d m : Ptr} (vd : SpanValid d Dex.size) (vm : SpanValid m Market.size)
    (dm : spansDisjoint d Dex.size m Market.size) (hd : STACK_MEM_HI.toNat + 4096 ≤ d.toNat)
    (hm : STACK_MEM_HI.toNat + 4096 ≤ m.toNat) {s t : SvmState} (h : sweepResolvedDust d m s = .ok () t) :
    MemStackOr s t (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) := by
  have fr (p l : Ptr) (vp : SpanValid p PortfolioHeader.size) (vl : SpanValid l Leg.size)
      (hp : p.toNat + PortfolioHeader.size.toNat ≤ STACK_MEM_HI.toNat + 4096)
      (hl : l.toNat + Leg.size.toNat ≤ STACK_MEM_HI.toNat + 4096)
      (pl : spansDisjoint p PortfolioHeader.size l Leg.size) : Frame d m p l :=
    ⟨vd, vm, vp, vl, dm, .inr (Nat.le_trans hp hd), .inr (Nat.le_trans hl hd), .inr (Nat.le_trans hp hm),
      .inr (Nat.le_trans hl hm), pl⟩
  have f1 := fr STACK_MEM_HI (STACK_MEM_HI + 1024) (by decide) (by decide) (by decide) (by decide) (by decide)
  have f2 := fr (STACK_MEM_HI + 2048) (STACK_MEM_HI + 3072) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨_, _, c1, -⟩ := sweep_keeps f1 Ctx.init h
  obtain ⟨_, _, c2, -⟩ := sweep_keeps f2 Ctx.init h
  intro x hx
  have out {p l : Ptr} (f : Frame d m p l) (w : Wall d m p l x) :
      inSpan p PortfolioHeader.size x ∨ inSpan l Leg.size x := by
    rcases w with a | a | a | a
    · exact (hx (.inr (.inl (inFieldSpans_inSpan f.vd (by decide) a)))).elim
    · exact (hx (.inr (.inr (inFieldSpans_inSpan f.vm (by decide) a)))).elim
    · exact .inl (inFieldSpans_inSpan f.vp (by decide) a)
    · exact .inr (inFieldSpans_inSpan f.vl (by decide) a)
  refine Classical.byCases (fun w1 : Wall d m _ _ x => c2.w x fun bad => ?_) fun w1 =>
    c1.w x fun bad => bad.elim (hx ∘ .inl) w1
  rcases bad with st | w2
  · exact hx (.inl st)
  rcases out f1 w1 with a | a
  all_goals rcases out f2 w2 with b | b
  all_goals exact not_inSpan_of_spansDisjoint (by decide) a b
theorem mktGlobalInv_resolved {m' m : Market} {a d : UInt64} (h : MktGlobalInv m) (hL : m'.adlLong =
    m.adlLong) (hS : m'.adlShort = m.adlShort) (hF : m'.maxFrontBps = m.maxFrontBps) (hI : m'.insFronted = 0) (hN :
    m'.resolvedNum = min a d) (hD : m'.resolvedDen = d) : MktGlobalInv m' := by
  refine ⟨hL ▸ h.1, hS ▸ h.2.1, hF ▸ h.2.2.1, Or.inr hI, fun _ => hI, fun _ => ?_⟩
  rw [hN, hD, UInt64ArithAuto.toNat_min]
  exact Nat.min_le_right _ _
/-- What `ResolveMarket` does to a market: nothing to its insurance ledger (`InsRel`), or it leaves it `RESOLVED`
    with `insFronted = 0` and with `insurance` not lowered while an insurance authority is set. -/
def ResolveRel (M M' : Market) : Prop := InsRel M M' ∨ (M'.status = STATUS_RESOLVED ∧ M'.insFronted.toNat = 0 ∧
  (M.insuranceAuth ≠ Pubkey.zero → M.insurance.toNat ≤ M'.insurance.toNat))
theorem resolveMarket_both (w : TypedWorld) : HandlerBoth ResolveRel w .resolveMarket :=
  pres_of_cpiFree (fun _ => by cpi_free) fun _ _ _ _ t hB hInv hRun => by
    obtain ⟨b, d, m, _, hd, hm, hDl, hMkt, -, pf, hFr, dexPre, rf4, run⟩ := (resolveMarket_effect hB hRun).2
    have above {i : Fin 2} (nd : b.tx.nonDup i = true) : STACK_MEM_HI.toNat + 4096 ≤ (b.tx.dataPtr i.val).toNat :=
      Nat.le_trans (by decide) (Nat.le_trans (b.tx.slot_info nd).1
        (FrameAuto.slot_data_span (w := 0) nd (Nat.zero_le _)).1)
    obtain ⟨D', M', cS, kS⟩ := sweep_keeps (pf.leg (i := 0) (by decide)) Ctx.init run
    rw [rf4, dexPre] at kS
    have dm := kS.dm rfl
    obtain ⟨e1, e2, e3, e4⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using dm.dex
    obtain ⟨k1, k2, k3, k4⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using dm.mkt
    have dexF : DexPresFields (Dex.read t b.dexData) (dexOf d) := cS.rd ▸ ⟨e1, e2, e3, e4, dm.buckets⟩
    have mktK : MktKeep (keptOf true true false) (Market.read t b.mktData) (mktOf m) :=
      cS.rm ▸ ⟨k2, k3, k1, fun h => dm.mktInv (mktGlobalInv_resolved h rfl rfl rfl rfl rfl rfl), k4⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hMk, -⟩ := id hInv
    have hMem : MemStackOr b.tx.sPre t (fun x => inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x) :=
      (hFr.weaken fun _ => Or.inr).trans_same (sweep_frame pf.vd pf.vm pf.dm (above (i := 0) (b.allNonDup 0))
        (above (i := 1) (b.allNonDup 1)) run)
    refine stepFacts_dexMkt hInv (b.allNonDup 0) (b.allNonDup 1) b.dex_writable b.mkt_writable hd hm hDl hMkt.2.1
      hMem (fun _ => dexF) (fun _ hm' hO hS hR => dirtyOK_market hm hm' hO hS hMkt (hR ▸ mktK) (hMk _ _ hm hMkt))
      (fun _ => .inl .refl) fun _ => ?_
    have rel : ResolveRel (mktOf m) M' := .inr ⟨congrArg (·.2.2.2.1) kS.mkt, kS.front rfl, kS.ins⟩
    exact cS.rm ▸ rel
section
variable {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {p : Pubkey}
theorem clock_foot {r : UInt64} {s t : SvmState} (hr : 40 ≤ s.stackSp.toNat)
    (h : Core.Kernels.getClockSlot s = .ok r t) : SymFrame (fun _ => False) s t ∧ StackStep s t 40 := by
  unfold Core.Kernels.getClockSlot at h
  svm_symexec +split h
  refine ⟨hframe.weaken_below fun x hx => Or.inl ?_, hstack⟩
  have := x.toNat_lt
  unfold WSpan at hx
  omega
theorem wspan_field {m off : UInt64} {n : Nat} {x : Ptr} (hv : SpanValid m Market.size)
    (hn : (UInt64.ofNat n).toNat = n) (hf : off.toNat + n ≤ Market.size.toNat) (h : WSpan (m + off) n x) :
    inFieldSpan m ⟨off, UInt64.ofNat n⟩ x :=
  (WSpan.iff_inSpan (len := UInt64.ofNat n) (hn.symm ▸ (hv.field_noWrap hf).2.1)).mp (hn.symm ▸ h)
/-- The market bytes `handleUpdateOracle` may write: mark, oracle slot, both `k` accumulators, premium EWMA. -/
abbrev oracleSpans : List FieldSpan := [⟨Market.markPriceOff, 8⟩, ⟨Market.lastOracleSlotOff, 8⟩,
  ⟨Market.kLongOff, 8⟩, ⟨Market.kShortOff, 8⟩, ⟨Market.premiumEwmaOff, 8⟩]
theorem oracle_keep {m : Ptr} {s t : SvmState} (hv : SpanValid m Market.size)
    (hW : StructMemWrites m oracleSpans s t) :
    MktKeep (keptOf false true true) (Market.read t m) (Market.read s m) ∧
      InsRel (Market.read s m) (Market.read t m) := by
  have fit : ∀ g ∈ oracleSpans, g.off.toNat + g.size.toNat ≤ Market.size.toNat := by decide
  have r8 := fun off h d => StructMemWrites.readU8_of_disj (off := off) hW hv h fit d
  have r16 := fun off h d => StructMemWrites.readU16_of_disj (off := off) hW hv h fit d
  have r32 := fun off h d => StructMemWrites.readU32_of_disj (off := off) hW hv h fit d
  have r64 := fun off h d => StructMemWrites.readU64_of_disj (off := off) hW hv h fit d
  have rPk := fun off h d => StructMemWrites.readPubkey_of_disj (off := off) hW hv h fit d
  refine ⟨?_, .ofEq ?_⟩
  all_goals simp (disch := decide) only [MktKeep, keptOf, mktFrozenFields, mktAuthKeys, marketRules, MktGlobalInv,
    Market.read, r8, r16, r32, r64, rPk, and_self, imp_self, Bool.false_eq_true, ↓reduceIte]
theorem oracle_writes {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t)
    (b : Lifecycle.UpdateOracleAccs.Bundle c metas signers ix p) (hv : SpanValid b.mktData Market.size) :
    StructMemWrites b.mktData oracleSpans b.tx.sPre t := by
  obtain ⟨⟨_, _, _, _⟩, _, ⟨rfl, _, rfl, rfl, rfl, rfl⟩, run⟩ :=
    via run (Lifecycle.UpdateOracleAccs.unpack_sound bounds)
  have hr : 4096 ≤ (serializeTx c metas signers ix p).stackSp.toNat := show 4096 ≤ STACK_MEM_HI.toNat by decide
  svm_symexec +split run using [clock_foot, sidePay_writes]
  all_goals first
    | exact ⟨Nat.le_trans (by omega) hstack.1, hstack.2⟩
    | refine (hframe.to_memStackOr (Nat.le_refl _)).weaken fun x => ?_
  all_goals
    repeat' refine fun h => Or.elim h ?_ ?_
    all_goals exact fun hx => ⟨_, by repeat (first | exact .head _ | apply List.Mem.tail),
      wspan_field hv (by decide) (by decide) hx⟩
theorem updateOracle_both (w : TypedWorld) : HandlerBoth InsRel w .updateOracle :=
  pres_of_cpiFree (fun _ => by cpi_free) fun _ _ _ _ _ hB hInv hRun => by
    obtain ⟨b, old, hOld, -⟩ := (oracle_effect hB hRun).1
    obtain ⟨hOwn, size, hMag, hWrt, hv, writes⟩ := (oracle_effect hB hRun).2 b old hOld
    have nd := b.allNonDup 0
    have hFrame := slot_dirty nd hOld size writes
    obtain ⟨m', hm', hO, hS, -, hR⟩ := Market.readBytes_commitTx b.tx rfl hFrame nd hOld (size ▸ Nat.le_refl _) hWrt
    have pre : mktOf old = Market.read b.tx.sPre b.mktData :=
      accountEq b.tx hOld ▸ Market.readBytes_eq_read_pre b.tx nd (accountEq b.tx hOld ▸ Nat.le_of_eq size.symm)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hMk, -⟩ := id hInv
    have keep := oracle_keep hv (oracle_writes hB hRun b hv)
    refine stepFacts_slot hInv hOld size hFrame (dirtyOK_market hOld hm' hO hS ⟨hOwn, size, hMag⟩ ?_
      (hMk _ _ hOld ⟨hOwn, size, hMag⟩)) (fun _ => .refl) fun a' ha' _ => ?_
    · rw [show mktOf m' = _ from hR, pre]
      exact keep.1
    · cases Option.some.inj (hm'.symm.trans ha')
      rw [show mktOf m' = _ from hR, pre]
      exact keep.2
theorem pubkeyCopy_written {dst src : Ptr} {s t : SvmState}
    (h : pubkeyCopy dst src s = .ok () t) : ∃ k, t = writePubkey s dst k := by
  cases h
  exact ⟨⟨_, _, _, _⟩, rfl⟩
theorem tradeSplit {c : Prop} [Decidable c] {a : SolanaM Unit} {b : SolanaM Bool}
    {cc : Bool → SolanaM Unit} {β : Type} {jp : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (ha : PureM a) (hb : PureM b) (hcc : ∀ z, PureM (cc z))
    (h : (if c then (a >>= fun _ => b >>= fun z => cc z >>= fun r => jp r) else jp ()) s = .ok r s') :
    jp () s = .ok r s' := by
  split at h
  · obtain ⟨-, h⟩ := bind_pureM_unit_ok ha h
    obtain ⟨z, -, h⟩ := bind_pureM_ok hb h
    obtain ⟨-, h⟩ := bind_pureM_unit_ok (hcc z) h
    exact h
  · exact h
theorem createMarket_birth (input : Ptr) (s s' : SvmState)
    (hLo : 400 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCreateMarket input s = .ok () s') :
    ∃ (dex mkt mint oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Lifecycle.CreateMarketAccs.unpack input s = .ok (dex, mkt, mint, oracleAuth, ix, progId) s ∧
      (SpanValid (AccountView.dataPtr mkt) Market.size →
        (Market.read s' (AccountView.dataPtr mkt)).adlShort = ADL_ONE ∧
        (Market.read s' (AccountView.dataPtr mkt)).insFronted = 0 ∧
        (Market.read s' (AccountView.dataPtr mkt)).maxFrontBps.toNat ≤ BPS_DEN.toNat) := by
  obtain ⟨⟨dex, mkt, mint, oracleAuth, ix, progId⟩, hU, h⟩ :=
    bind_pureM_ok (PureM.bind (PeelFrameAuto.instUnpack4 input _).pureM fun _ => PureM.pure _) h
  refine ⟨dex, mkt, mint, oracleAuth, ix, progId, hU, fun hv => ?_⟩
  svm_symexec h using [simplePrivate% checkFreshAccount]
  iterate 2 replace h := AbstractTradeAndLiqSpecs.conditionalRead h rfl rfl
  svm_symexec h
  replace h := tradeSplit (PureM.require _ _) (PeelFrameAuto.pureM_pubkeyIsZero _) (fun _ => PureM.require _ _) h
  svm_symexec h
  svm_symexec h using [clock_foot]
  obtain ⟨_, _⟩ := pubkeyCopy_written hcopy
  obtain ⟨_, _⟩ := pubkeyCopy_written hcopy_1
  have born := (show Market.read s₂₄ mkt.dataPtr = _ from by svm_struct_update)
  have tail : StructMemWrites mkt.dataPtr [⟨Market.rewardRecipientOff, 32⟩, ⟨Market.fundingCfgOff, 8⟩,
      ⟨Market.premiumEwmaOff, 8⟩, ⟨Market.insuranceAuthOff, 32⟩, ⟨Market.bufferAuthOff, 32⟩] s₂₄ s' := by
    have top := Nat.le_trans hstack.2 hHi
    clear hframe hstack
    svm_symexec +split h
    all_goals
      refine (hframe.to_memStackOr top).weaken fun x => ?_
      repeat' refine fun h => Or.elim h ?_ ?_
      all_goals exact fun hx => ⟨_, by repeat (first | exact .head _ | apply List.Mem.tail),
        wspan_field hv (by decide) (by decide) hx⟩
  refine ⟨(StructMemWrites.readU64_of_disj tail hv (by decide) (by decide) (by decide)).trans
      (congrArg Market.adlShort born), (StructMemWrites.readU64_of_disj tail hv (by decide) (by decide)
      (by decide)).trans (congrArg Market.insFronted born), ?_⟩
  rw [show (Market.read s' mkt.dataPtr).maxFrontBps = _ from (StructMemWrites.readU16_of_disj tail hv (by decide)
    (by decide) (by decide)).trans (congrArg Market.maxFrontBps born)]
  simpa only [UInt64.le_iff_toNat_le, UInt16.toNat_toUInt64] using hreq_2
theorem createMarket_both (w : TypedWorld) : HandlerBoth InsRel w .createMarket :=
  pres_of_cpiFree (fun _ => by cpi_free_loops) fun _ _ _ _ _ bounds inv run => by
    obtain ⟨b, _, _, hd, hm, isDex, size, magic, wd, wm, frame, dex, _, vm, born⟩ := createMarket_effect bounds run
    obtain ⟨_, _, _, _, _, _, parse, rules⟩ := createMarket_birth _ _ _ (show 400 ≤ STACK_MEM_HI.toNat by decide)
      (Nat.le_refl _) run
    obtain ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.CreateMarketAccs.unpack_sound bounds parse
    obtain ⟨short, fronted, front⟩ := rules vm
    simp only [mktFields, Prod.mk.injEq] at born
    exact stepFacts_dexMkt inv (b.allNonDup 0) (b.allNonDup 1) wd wm hd hm isDex size frame
      (fun _ => dex ▸ ⟨rfl, rfl, rfl, rfl, id⟩)
      (fun _ hm' _ hS hR => DirtyOK.of_lookups hm hm' (fun _ _ => hR ▸ ⟨UInt64.le_of_eq born.2.2.1,
          UInt64.le_of_eq short, front, Or.inr fronted, fun _ => fronted,
          fun r => absurd (born.2.1.symm.trans r) (by decide)⟩)
        (absurd · (not_pfl (hS.trans size))) (fun h => absurd (h.2.2.symm.trans magic) (by decide))
        (absurd · (not_retired magic))) (fun _ => .refl) fun isM => absurd (isM.2.2.symm.trans magic) (by decide)
theorem initDex_rel (w : TypedWorld) : HandlerRel InsRel w .initDex := (initDex_both w).rel
theorem initDex_pres (w : TypedWorld) : HandlerKept w .initDex := (initDex_both w).kept
theorem createMarket_rel (w : TypedWorld) : HandlerRel InsRel w .createMarket := (createMarket_both w).rel
theorem createMarket_pres (w : TypedWorld) : HandlerKept w .createMarket := (createMarket_both w).kept
theorem updateOracle_rel (w : TypedWorld) : HandlerRel InsRel w .updateOracle := (updateOracle_both w).rel
theorem updateOracle_pres (w : TypedWorld) : HandlerKept w .updateOracle := (updateOracle_both w).kept
theorem initPortfolio_rel (w : TypedWorld) : HandlerRel InsRel w .initPortfolio := (initPortfolio_both w).rel
theorem initPortfolio_pres (w : TypedWorld) : HandlerKept w .initPortfolio := (initPortfolio_both w).kept
theorem startWindDown_rel (w : TypedWorld) : HandlerRel InsRel w .startWindDown := (startWindDown_both w).rel
theorem startWindDown_pres (w : TypedWorld) : HandlerKept w .startWindDown := (startWindDown_both w).kept
theorem resolveMarket_rel (w : TypedWorld) : HandlerRel ResolveRel w .resolveMarket := (resolveMarket_both w).rel
theorem resolveMarket_pres (w : TypedWorld) : HandlerKept w .resolveMarket := (resolveMarket_both w).kept
theorem closeAccount_rel (w : TypedWorld) : HandlerRel InsRel w .closeAccount := (closeAccount_both w).rel
theorem closeAccount_pres (w : TypedWorld) : HandlerKept w .closeAccount := (closeAccount_both w).kept
theorem setPortfolioMatcher_rel (w : TypedWorld) : HandlerRel InsRel w .setPortfolioMatcher :=
  (setPortfolioMatcher_both w).rel
theorem setPortfolioMatcher_pres (w : TypedWorld) : HandlerKept w .setPortfolioMatcher :=
  (setPortfolioMatcher_both w).kept
/-- All 8 compiled simple handlers preserve the invariant, frozen fields and ledger inequality. -/
theorem simpleOpsPres (w : TypedWorld) : SimpleOpsPres w :=
  ⟨(initDex_both w).pres, (createMarket_both w).pres, (updateOracle_both w).pres, (initPortfolio_both w).pres,
    (startWindDown_both w).pres, (resolveMarket_both w).pres, (closeAccount_both w).pres,
    (setPortfolioMatcher_both w).pres⟩
end
end Percolator.Verify.PromiseCoreWaveHandlersSimple
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreWaveHandlersSimple."
