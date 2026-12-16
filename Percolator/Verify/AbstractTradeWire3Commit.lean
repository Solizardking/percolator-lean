import Percolator.Verify.AbstractTradeWire3Netted
namespace Percolator.Verify.AbstractTradeWire3
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxCommitAuto
open LeanSVM.Verify.FrameAuto LeanSVM.Verify.HandlerAuto LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.MathAuto (toNat_add_eq toNat_sub_eq toNat_mul_eq checkedAdd64_lift)
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open AbstractKernelInvPfl (closeCap_frame portfolioReads)
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedVaultWire (DirtyOK stepFacts_core)
open TypedArrayAuto
attribute [local svm_symexec_rule] step_kernelClock
/-- Shared `commitTx` StepFacts lifter for BOTH Op 11 (`handleTrade`) and Op 23 (`handleTradeWithMatcher`):
the program-owned slots are written through their data only, the `cpi` slots are foreign-owned. -/
theorem commitTx_tradeStepFacts {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {k : Nat} (b : TxSlotBundle c metas signers ix w.progId k)
    {sPost : SvmState} {iDex iPfl1 iPfl2 : Fin k} {mktSlots : List (Fin k)} {cpi dirty : List Nat}
    (dex : Owned b iDex Dex.size MAGIC_DEX) (pfl1 : Owned b iPfl1 PflOff.size MAGIC_PORTFOLIO)
    (pfl2 : Owned b iPfl2 PflOff.size MAGIC_PORTFOLIO)
    (hDPres : DexPres (Dex.read b.sPre (b.dataPtr iDex.val)) (Dex.read sPost (b.dataPtr iDex.val)))
    (hP1Pres : PflPres b.sPre sPost (b.dataPtr iPfl1.val)) (hP2Pres : PflPres b.sPre sPost (b.dataPtr iPfl2.val))
    (hMktSpec : ∀ im ∈ mktSlots, Owned b im Market.size MAGIC_MARKET ∧ MktPres (Market.read b.sPre (b.dataPtr im.val))
    (Market.read sPost (b.dataPtr im.val)))
    (hMem : MemStackOr b.sPre sPost (fun x => b.inDirtySlots cpi x ∨ b.inDirtyDataSlots dirty x))
    (hData : ∀ i : Fin k, i.val ∈ dirty → i = iDex ∨ i = iPfl1 ∨ i = iPfl2 ∨ i ∈ mktSlots) (hCpi : ∀ i : Fin k, i.val ∈
    cpi → b.key i ≠ w.vaultKey ∧ (∃ oa : ChainAcct, c.accts (b.key i) = some oa ∧ oa.owner ≠ w.progId) ∧ ∀ a', (commitTx
    c metas signers sPost).accts (b.key i) = some a' → a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET)
    (hInv : w.Inv c) : StepFacts w (.live .trade) c (commitTx c metas signers sPost) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hMk, hPf⟩ := id hInv
  have hAll := mem_cpi_dirty b hMem
  have kinds (i : Fin k) (hi : i.val ∈ cpi ++ dirty) := (List.mem_append.mp hi).imp (hCpi i) (hData i)
  have hHdr {i : Fin k} {size : UInt64} {magic : UInt32} (o : Owned b i size magic) :=
    owned_hdr_unchanged b hMem (fun j hj => (hCpi j hj).2.1) o
  let Dirty (key : Pubkey) := ∃ i : Fin k, i.val ∈ cpi ++ dirty ∧ b.nonDup i = true ∧ b.key i = key
  have hClean {key : Pubkey} {old : ChainAcct} (hOld : c.accts key = some old) (hKey : ¬ Dirty key) :
      (commitTx c metas signers sPost).accts key = some old :=
    (b.commitTx_untouched_of_memStackOr rfl hAll (fun i nd eq mem => hKey ⟨i, mem, nd, eq⟩)
      (notNew_of_present hOld)).trans hOld
  obtain ⟨d', hd', hDOwn, hDSz, hDex⟩ := commitStructRel (svm_codec Dex) DexPres ⟨dex.nd, dex.wr⟩
    (Nat.le_of_eq dex.is.2.1.symm) (hHdr dex) hDPres
  change DexPres (dexOf (b.acct iDex)) (dexOf d') at hDex
  have hIsDex' : IsDexAcct w.progId d' := ⟨hDOwn.trans dex.is.1, hDSz.trans dex.is.2.1, hDex.1.trans dex.is.2.2⟩
  refine stepFacts_core hInv Dirty (fun key a hk ha => ⟨a, hClean ha hk, rfl, rfl⟩) ?_ ?_ ?_
  · intro key hk hOld a hPost
    exact commitTx_preserves_pred_of_dirtySlots b
      (fun key a => c.accts key = none → ¬ Dirty key → a.owner = Pubkey.zero ∧ a.data.size = 0)
      (fun _ _ _ h => h) (fun _ _ _ _ => ⟨rfl, rfl⟩)
      (fun _ _ old missing _ => nomatch old.symm.trans missing) hAll
      (fun i hi nd _ _ _ h => False.elim (h ⟨i, hi, nd, rfl⟩)) key a hPost hOld hk
  · rintro key ⟨i, hi, nd, rfl⟩
    rcases kinds i hi with ⟨_, ⟨old, hOld, hNe⟩, hRet⟩ | rfl | rfl | rfl | hm
    · refine ⟨fun a ha hm _ => (hRet a ha).elim (fun _ => absurd hm.2.1 (by omega : a.data.size ≠ 464))
          fun hM => absurd (hM.symm.trans hm.2.2) (by decide),
        fun a ha hp _ => (hRet a ha).elim (fun _ => absurd hp.2.1 (by omega : a.data.size ≠ 976))
          fun hM => absurd (hM.symm.trans hp.2.2) (by decide),
        fun _ ha hm _ => acct_clash (·.owner) ha hOld hm.1 rfl (Ne.symm hNe) |>.elim,
        fun _ ha hr => acct_clash (·.owner) ha hOld hr.1 rfl (Ne.symm hNe) |>.elim⟩
    · exact DirtyOK.sized dex.old hd' (dex.is.2.1 ▸ by decide) (hIsDex'.2.1 ▸ by decide) (hIsDex'.2.1 ▸ by decide)
        (fun hr => absurd (hr.2.2.symm.trans dex.is.2.2) (by decide))
    · exact dirtyOK_pfl pfl1 (hHdr pfl1) hP1Pres (hPf _ _ pfl1.old pfl1.is)
    · exact dirtyOK_pfl pfl2 (hHdr pfl2) hP2Pres (hPf _ _ pfl2.old pfl2.is)
    · obtain ⟨o, hPres⟩ := hMktSpec i hm
      obtain ⟨post, hPost, hOwner, hSize, hPres'⟩ := commitStructRel (svm_codec Market) MktPres ⟨o.nd, o.wr⟩
        (Nat.le_of_eq o.is.2.1.symm) (hHdr o) hPres
      exact TypedVaultWire.dirtyOK_market o.old hPost hOwner hSize o.is
        ⟨hPres'.2.1, hPres'.2.2.2.2.2.2.1, hPres'.1, hPres'.2.2.2.2.2.2.2⟩ (hMk _ _ o.old o.is)
  · intro d v hd hv hIsD0 hVk hBk hIsV hMint hOwn hDel hBack
    have hVault : ¬ Dirty w.vaultKey := by
      rintro ⟨i, hi, _, hk⟩
      have hv' : c.accts (b.key i) = some v := hk ▸ hv
      rcases kinds i hi with ⟨hNeV, _, _⟩ | rfl | rfl | rfl | hm
      · exact hNeV hk
      all_goals first
        | exact acct_clash (·.data.size) dex.old hv' dex.is.2.1 hIsV.2.1 (by decide)
        | exact acct_clash (·.data.size) pfl1.old hv' pfl1.is.2.1 hIsV.2.1 (by decide)
        | exact acct_clash (·.data.size) pfl2.old hv' pfl2.is.2.1 hIsV.2.1 (by decide)
        | exact acct_clash (·.data.size) (hMktSpec i hm).1.old hv' (hMktSpec i hm).1.is.2.1 hIsV.2.1 (by decide)
    have hv' := hClean hv hVault
    by_cases hk : b.key iDex = w.dexKey
    · obtain rfl := Option.some.inj (dex.old.symm.trans (hk.symm ▸ hd))
      exact ⟨d', v, hk ▸ hd', hIsDex', hDex.2.2.1.trans hVk, hDex.2.2.2.2 hBk, hDex.2.1, hv', hIsV,
        hMint.trans hDex.2.1.symm, hOwn, hDel, hDex.2.2.2.1.symm ▸ hBack,
        Nat.le_of_eq (congrArg (_ + UInt64.toNat ·) hDex.2.2.2.1), fun _ => Nat.le_refl _⟩
    · have hd' : (commitTx c metas signers sPost).accts w.dexKey = some d := by
        apply hClean hd
        rintro ⟨i, hi, _, he⟩
        have hd'' : c.accts (b.key i) = some d := he ▸ hd
        rcases kinds i hi with ⟨_, ⟨a, ha, hNe⟩, _⟩ | rfl | rfl | rfl | hm
        · exact acct_clash (·.owner) ha hd'' rfl hIsD0.1 hNe
        · exact hk he
        all_goals first
          | exact acct_clash (·.data.size) pfl1.old hd'' pfl1.is.2.1 hIsD0.2.1 (by decide)
          | exact acct_clash (·.data.size) pfl2.old hd'' pfl2.is.2.1 hIsD0.2.1 (by decide)
          | exact acct_clash (·.data.size) (hMktSpec i hm).1.old hd''
              (hMktSpec i hm).1.is.2.1 hIsD0.2.1 (by decide)
      exact ⟨d, v, hd', hIsD0, hVk, hBk, rfl, hv', hIsV, hMint, hOwn, hDel, hBack,
        Nat.le_refl _, fun _ => Nat.le_refl _⟩
theorem Owned.fits {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n} {i : Fin n}
    {size : UInt64} {magic : UInt32} (o : Owned b i size magic) : size.toNat ≤ (b.acct i).data.size :=
  Nat.le_of_eq o.is.2.1.symm
theorem Owned.valid {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {i : Fin n} {sz : UInt64} {magic : UInt32} (o : Owned b i sz magic) : SpanValid (b.dataPtr i.val) sz :=
  FrameAuto.slot_spanValid (FrameAuto.slot_data_span o.nd (Nat.le_add_right_of_le o.fits)) o.nd
theorem Owned.commit_read {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n} {i : Fin n}
    {size : UInt64} {magic : UInt32} {sPost : SvmState} {α : Type} (o : Owned b i size magic)
    (codec : TypedStructCodec α) (fits : codec.size.toNat ≤ size.toNat)
    (header : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88) : ∃ a, (commitTx c metas signers sPost).accts (b.key i)
    = some a ∧ a.owner = (b.acct i).owner ∧ a.data.size = (b.acct i).data.size ∧ codec.readBytes a.data = codec.read
    sPost (b.dataPtr i.val) :=
  commitStructRel codec (fun _ new => new = codec.read sPost (b.dataPtr i.val))
    ⟨o.nd, o.wr⟩ (Nat.le_trans fits o.fits) header rfl
theorem Owned.not_pfl_post {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n} {i : Fin n}
    {size : UInt64} {magic : UInt32} {sPost : SvmState} (o : Owned b i size magic) (ne : size.toNat ≠ PflOff.size.toNat)
    (header : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88) : ∀ a, (commitTx c metas signers sPost).accts (b.key i)
    = some a → ¬ IsPflAcct pid a := by
  have post := (TxCommitFrame.readback_of_header ⟨o.nd, o.wr⟩ header).1
  intro a lookup live
  obtain rfl := Option.some.inj (post.lookup.symm.trans lookup)
  exact ne (o.is.2.1.symm.trans (post.data_size_eq.symm.trans live.2.1))
/-- The memory and committed-account evidence consumed by portfolio-sum transport. -/
structure TradeCreditEvidence {c metas signers ix pid n}
    (b : TxSlotBundle c metas signers ix pid n) (sPost : SvmState) (d l r : Fin n) : Prop where
  dex : Owned b d Dex.size MAGIC_DEX
  left : Owned b l PflOff.size MAGIC_PORTFOLIO
  right : Owned b r PflOff.size MAGIC_PORTFOLIO
  different : l ≠ r
  dexHeader : AccMemUnchanged b.sPre sPost (b.slotPtr d.val) 88
  leftHeader : AccMemUnchanged b.sPre sPost (b.slotPtr l.val) 88
  rightHeader : AccMemUnchanged b.sPre sPost (b.slotPtr r.val) 88
  leftPres : PflPres b.sPre sPost (b.dataPtr l.val)
  rightPres : PflPres b.sPre sPost (b.dataPtr r.val)
  leftDex : (PortfolioHeader.read b.sPre (b.dataPtr l.val)).dex = b.key d
  rightDex : (PortfolioHeader.read b.sPre (b.dataPtr r.val)).dex = b.key d
  credit : TradeCreditFlow (b.dataPtr d.val) (b.dataPtr l.val) (b.dataPtr r.val) b.sPre sPost 0
  frame : AccountFrame c (commitTx c metas signers sPost) (fun key =>
    key = b.key l ∨ key = b.key r ∨ ∃ a, c.accts key = some a ∧ ¬ IsPflAcct pid a)
  backward : ∀ key a, (commitTx c metas signers sPost).accts key = some a → IsPflAcct pid a →
    key = b.key l ∨ key = b.key r ∨ ∃ old, c.accts key = some old ∧ IsPflAcct pid old
  dexFrame : ∀ key a, key ≠ b.key d → c.accts key = some a → IsDexAcct pid a →
    (commitTx c metas signers sPost).accts key = some a
theorem credit_evidence_of_memory {c metas signers ix pid n} (b : TxSlotBundle c metas signers ix pid n)
    {sPost : SvmState} {d l r : Fin n} {markets : List (Fin n)} {cpi dirty : List Nat}
    (dex : Owned b d Dex.size MAGIC_DEX) (left : Owned b l PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b r PflOff.size MAGIC_PORTFOLIO) (different : l ≠ r) (lp : PflPres b.sPre sPost (b.dataPtr l.val))
    (rp : PflPres b.sPre sPost (b.dataPtr r.val)) (ld : (PortfolioHeader.read b.sPre (b.dataPtr l.val)).dex = b.key d)
    (rd : (PortfolioHeader.read b.sPre (b.dataPtr r.val)).dex = b.key d)
    (credit : TradeCreditFlow (b.dataPtr d.val) (b.dataPtr l.val) (b.dataPtr r.val) b.sPre sPost 0)
    (market : ∀ i ∈ markets, Owned b i Market.size MAGIC_MARKET)
    (mem : MemStackOr b.sPre sPost (fun x => b.inDirtySlots cpi x ∨ b.inDirtyDataSlots dirty x))
    (data : ∀ i : Fin n, i.val ∈ dirty → i = d ∨ i = l ∨ i = r ∨ i ∈ markets) (foreign : ∀ i : Fin n, i.val ∈ cpi → (∃
    old, c.accts (b.key i) = some old ∧ old.owner ≠ pid) ∧ ∀ a, (commitTx c metas signers sPost).accts (b.key i) = some
    a → ¬ IsPflAcct pid a) (frame : AccountFrame c (commitTx c metas signers sPost) (fun key => key = b.key l ∨ key =
    b.key r ∨ ∃ a, c.accts key = some a ∧ ¬ IsPflAcct pid a)) : TradeCreditEvidence b sPost d l r := by
  have header {i : Fin n} {sz : UInt64} {magic : UInt32} (o : Owned b i sz magic) :=
    owned_hdr_unchanged b mem (fun j hj => (foreign j hj).1) o
  have allMem := mem_cpi_dirty b mem
  have backward := commitTx_no_new_portfolios b (b.key l) (b.key r) allMem (by
    intro i hi _
    rcases List.mem_append.mp hi with hc | hd
    · exact Or.inr (Or.inr (foreign i hc).2)
    · rcases data i hd with rfl | rfl | rfl | hm
      · exact Or.inr (Or.inr (dex.not_pfl_post (by decide) (header dex)))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ((market i hm).not_pfl_post (by decide) (header (market i hm)))))
  have dexFrame : ∀ key a, key ≠ b.key d → c.accts key = some a → IsDexAcct pid a →
      (commitTx c metas signers sPost).accts key = some a := fun key a ne old live =>
    (b.commitTx_untouched_of_memStackOr rfl allMem (fun i _ eq mem => by
      have old' : c.accts (b.key i) = some a := eq ▸ old
      rcases List.mem_append.mp mem with hc | hd
      · obtain ⟨⟨_, lookup, owner⟩, _⟩ := foreign i hc
        exact acct_clash (·.owner) lookup old' rfl live.1 owner
      · rcases data i hd with rfl | rfl | rfl | hm
        · exact ne eq.symm
        all_goals first
          | exact acct_clash (·.data.size) left.old old' left.is.2.1 live.2.1 (by decide)
          | exact acct_clash (·.data.size) right.old old' right.is.2.1 live.2.1 (by decide)
          | exact acct_clash (·.data.size) (market i hm).old old' (market i hm).is.2.1 live.2.1 (by decide))
      (notNew_of_present old)).trans old
  exact ⟨dex, left, right, different, header dex, header left, header right,
    lp, rp, ld, rd, credit, frame, backward, dexFrame⟩
theorem dataSlots_frame {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {d m l r : Fin n} (dex : Owned b d Dex.size MAGIC_DEX) (mkt : Owned b m Market.size MAGIC_MARKET)
    (left : Owned b l PflOff.size MAGIC_PORTFOLIO) (right : Owned b r PflOff.size MAGIC_PORTFOLIO)
    (dm : d ≠ m) (dl : d ≠ l) (dr : d ≠ r) (ml : m ≠ l) (mr : m ≠ r) (lr : l ≠ r) :
    QuadFrame (b.dataPtr d.val) (b.dataPtr m.val) (b.dataPtr l.val) (b.dataPtr r.val) := by
  have disj {i j : Fin n} {u v : UInt64} {p q : UInt32} (a : Owned b i u p) (z : Owned b j v q) (ne : i ≠ j) :=
    b.lift_disj_data ne a.nd z.nd a.fits z.fits
  exact ⟨⟨dex.valid, mkt.valid, left.valid, disj dex mkt dm, disj dex left dl, disj mkt left ml⟩,
    ⟨dex.valid, mkt.valid, right.valid, disj dex mkt dm, disj dex right dr, disj mkt right mr⟩, disj left right lr⟩
theorem dataSlots_wall {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {d m l r : Fin n} (dex : Owned b d Dex.size MAGIC_DEX) (mkt : Owned b m Market.size MAGIC_MARKET)
    (left : Owned b l PflOff.size MAGIC_PORTFOLIO) (right : Owned b r PflOff.size MAGIC_PORTFOLIO) :
    ∀ x, QuadWall (b.dataPtr d.val) (b.dataPtr m.val) (b.dataPtr l.val) (b.dataPtr r.val) x →
      b.inDirtyDataSlots [d.val, m.val, l.val, r.val] x := by
  have fits := And.intro dex.fits (And.intro mkt.fits (And.intro left.fits right.fits))
  have nds := And.intro dex.nd (And.intro mkt.nd (And.intro left.nd right.nd))
  unfold QuadWall
  svm_wall_sub
/-- A pure two-way choice feeding a continuation: keep only the continuation. -/
theorem pureIteBind {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM α} [SvmPeel.PureOp a]
    [SvmPeel.PureOp b] {f : α → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if c then a >>= f else b >>= f) s = .ok r s') : ∃ v, f v s = .ok r s' := by
  split at h
  all_goals exact (SvmPeel.bind_pureM_ok h).imp fun _ => And.right
/-! ### 6. Op 23 (`handleTradeWithMatcher_pres` & `handleTradeWithMatcher_h2b_im_enforced`) and Op 11 -/
section Op23Matcher
abbrev fullBundle {c metas signers ix} (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey) :=
  CommitCoverage.fullBundle (progId := progId) hB
theorem checked_portfolio_dex {c metas signers ix pid n} (b : TxSlotBundle c metas signers ix pid n)
    {i j : Fin n} (nd : b.nonDup j = true) (check : readPubkey b.sPre (b.dataPtr i.val + PortfolioHeader.dexOff) =
    readPubkey b.sPre (AccountView.keyPtr (b.slotPtr j.val))) : (PortfolioHeader.read b.sPre (b.dataPtr i.val)).dex =
    b.key j :=
  (portfolio_dex_projection _ _).trans (check.trans (b.lift_read_keyPtr nd))
theorem checked_portfolio_dex_cpi {c metas signers ix pid n} (b : TxSlotBundle c metas signers ix pid n)
    {i j : Fin n} {hCpi : VerifyCpiHandler} (nd : b.nonDup j = true) (check : readPubkey (b.sPreCpi hCpi) (b.dataPtr
    i.val + PortfolioHeader.dexOff) = readPubkey (b.sPreCpi hCpi) (AccountView.keyPtr (b.slotPtr j.val))) :
    (PortfolioHeader.read b.sPre (b.dataPtr i.val)).dex = b.key j := by
  have same (ptr : Ptr) : readPubkey (b.sPreCpi hCpi) ptr = readPubkey b.sPre ptr :=
    congrArg (memReadPubkey · ptr) (b.sPreCpi_mem hCpi)
  exact checked_portfolio_dex b nd ((same _).symm.trans (check.trans (same _)))
theorem trade_account_frame {c metas signers ix pid} {sPost : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (len : 6 ≤ metas.length)
    (dex : Owned (fullBundle bounds pid) ⟨0, by omega⟩ Dex.size MAGIC_DEX)
    (market : Owned (fullBundle bounds pid) ⟨1, by omega⟩ Market.size MAGIC_MARKET)
    (memory : MemStackOr (fullBundle bounds pid).sPre sPost ((fullBundle bounds pid).inDirtyDataSlots [0, 1, 2, 4])) :
    AccountFrame c (commitTx c metas signers sPost) (fun key => key = (fullBundle bounds pid).key ⟨2, by omega⟩ ∨ key =
    (fullBundle bounds pid).key ⟨4, by omega⟩ ∨ ∃ a, c.accts key = some a ∧ ¬ IsPflAcct pid a) := by
  apply accountFrame_of_avoid bounds rfl memory
  apply SlotsAvoid.of_dirtyDataSlots
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with eq | eq | eq | eq
  · rw [show i = ⟨0, by omega⟩ from Fin.ext eq]
    exact Or.inr (Or.inr (owned_nonPfl dex (by decide)))
  · rw [show i = ⟨1, by omega⟩ from Fin.ext eq]
    exact Or.inr (Or.inr (owned_nonPfl market (by decide)))
  · exact Or.inl (congrArg (fullBundle bounds pid).key (Fin.ext eq))
  · exact Or.inr (Or.inl (congrArg (fullBundle bounds pid).key (Fin.ext eq)))
theorem nonDup_of_marker_above {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey) {j : Nat} (hj : j < metas.length) {s : SvmState}
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = (fullBundle hB progId).sPre.mem x)
    (hMark : s.mem ((fullBundle hB progId).slotPtr j) = ABI.nonDupMarker) : (fullBundle hB progId).nonDup ⟨j, hj⟩ = true
    :=
  have hv := (fullBundle hB progId).validInput
  have hj' : j < (fullBundle hB progId).specs.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hj
  (CommitCoverage.full_nonDup hB _).2 (nonDup_of_marker_on_validInput hv hj' ((hAbv _ (by
    rw [hv.accPtr_toNat (Nat.le_of_lt hj')]
    omega)).symm.trans hMark))
theorem checkOwnedMagic_fields {acc : AccountView} {pid : Ptr} {sz : UInt64} {mg : UInt32} {err : UInt64}
    {s s' : SvmState} (h : checkOwnedMagic acc pid sz mg err s = .ok () s') :
    readPubkey s (AccountView.ownerPtr acc) = readPubkey s pid ∧
      s.readU64 (acc + ABI.accDataLenOffset) = sz ∧ s.readU32 (AccountView.dataPtr acc) = mg ∧ s' = s := by
  svm_symexec h using [@checkOwnedMagic, @checkMagic]
  exact ⟨howned, howned_1, howned_2, hpost⟩
theorem prep_arith {mktArr reqBuf i : UInt64} (hi : i.toNat < 8) (hRM : reqBuf.toNat + 416 ≤ mktArr.toNat)
    (hM : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat) :
    (i + 1).toNat = i.toNat + 1 ∧ (mktArr + i * 8).toNat = mktArr.toNat + i.toNat * 8 ∧
      (reqBuf + 32 + i * 48).toNat = reqBuf.toNat + 32 + i.toNat * 48 ∧ UInt64.ofNat (i.toNat * 8) = i * 8 := by
  have : STACK_MEM_HI.toNat = 12884901888 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals u64_arith
theorem step_checkDistinct {β : Type} {r : β} {s t : SvmState} {arr mid n : UInt64} {f : Unit → SolanaM β}
    (run : (checkDistinctMarketIdLoop arr mid 0 n >>= f) s = .ok r t) : f () s = .ok r t := by
  obtain ⟨⟨⟩, u, scan, rest⟩ := (bind_ok_iff ..).mp run
  have same (i : UInt64) : PureM (checkDistinctMarketIdLoop arr mid i n) := by
    induction i using checkDistinctMarketIdLoop.induct (count := n) with
    | case1 i hi ih =>
      rw [checkDistinctMarketIdLoop, dite_eq_left hi]
      exact .bind (.loadU64 _ _) fun _ => .bind (.loadU64 _ _) fun _ => .bind (.require _ _) fun _ => ih
    | case2 i hi =>
      rw [checkDistinctMarketIdLoop, dite_eq_right hi]
      exact PureM.pure _
  exact same 0 _ _ _ scan ▸ rest
end Op23Matcher
end Percolator.Verify.AbstractTradeWire3
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeWire3."
