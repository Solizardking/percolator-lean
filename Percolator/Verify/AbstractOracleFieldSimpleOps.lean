/- Routing (`routeOK`), oracle update (`update`), dirty-slot bridge (`frozen_of_dirty`), and simple/vault ops. -/
import Percolator.Verify.AbstractCoreExactRules
import Percolator.Verify.AbstractCoreLiveOps
import Percolator.Verify.AbstractTradeWire2
import Percolator.Verify.AbstractOracleFieldIdK

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator TypedAccounts Core Core.Kernels Core.Kernels.Specs
open Percolator.Verify TypedChainComposition AbstractCoreExactRules AbstractToken2022VaultCpi AbstractCoreLiveInsBuf
open AbstractCoreLiveClaim AbstractCoreLiveTradeCore AbstractVaultSpecs
  TypedVaultWire AbstractTradeWire1 AbstractTradeWire2
open AbstractOracleFieldIdK AgaveAuto TxCommitAuto
namespace Percolator.Verify.AbstractOracleFieldSimpleOps

theorem not_mkt_of_pflSize {p : Pubkey} {a : ChainAcct} (h : a.data.size = PflOff.size.toNat)
    (hm : IsMktAcct p a) : False := absurd (h ▸ hm.2.1) (by decide)
abbrev DirtyDataN {n : Nat} {c ms sg ix pid} (b : TxSlotBundle c ms sg ix pid n) (ds : List Nat) (x : Ptr) : Prop :=
  ∃ (j : Nat) (hj : j < ms.length), j ∈ ds ∧ NdSlot c ms sg j hj ∧ inSpanNat (b.dataPtr j)
    ((c.acctOrEmpty (ms[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat) x
theorem dirty_liftN {n c ms sg ix pid} {b : TxSlotBundle c ms sg ix pid n} {ds : List Nat} {x : Ptr}
    (h : b.inDirtyDataSlots ds x) : DirtyDataN b ds x := let ⟨i, m, nd, lo, hi⟩ := h
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt b.hLen, m, b.hNonDup i nd, lo, hi⟩
theorem slot_avoidN {n c ms sg ix pid} (b : TxSlotBundle c ms sg ix pid n) {ds0 ds1 : List Nat} {j : Nat}
    (hj : j < ms.length) (ndj : NdSlot c ms sg j hj) (c1 : j ∉ ds1)
    {x : Ptr} (hxF : inSlotFull (b.slotPtr j) (c.acctOrEmpty (ms[j]'hj).key).data.size x)
    (hx0 : j ∉ ds0 ∨ x.toNat < (b.slotPtr j).toNat + 88) :
    ¬ ((DirtyDataN b ds0 x ∨ b.inDirtySlots ds1 x) ∨ x.toNat < ACC_MEM_LO.toNat) := fun
  | .inl (.inl ⟨i, hi, mi, ndi, hit⟩) =>
    have hs : b.slotPtr i = accPtr ACC_MEM_LO (txAccSpecs c ms sg) i := rfl
    have ihi : (b.slotPtr i).toNat + 88 + (c.acctOrEmpty (ms[i]'hi).key).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hs ▸ (serializeTx_slot_info c ms sg ix pid b.hB hi ndi).2.1
    have hd : (b.dataPtr i).toNat = (b.slotPtr i).toNat + 88 := dataPtr_toNat_of_lt (a := b.slotPtr i) (by omega)
    if eq : i = j then hx0.elim (fun h => h (eq ▸ mi)) fun h88 => Nat.not_lt_of_ge (eq ▸ hd ▸ hit.1) h88
    else inSlotFull_disjoint_of_ne c ms sg ix pid b.hB hi hj eq ndi ndj hxF
      ⟨Nat.le_trans (Nat.le_add_right _ 88) (hd ▸ hit.1), Nat.lt_of_lt_of_le ((hs ▸ hd) ▸ hit.2) (by omega)⟩
  | .inl (.inr ⟨i, mi, ndi, hit⟩) => inSlotFull_disjoint_of_ne c ms sg ix pid b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) hj (fun eq => c1 (eq ▸ mi)) (b.hNonDup i ndi) ndj hxF hit
  | .inr low => Nat.not_lt_of_ge (Nat.le_trans (serializeTx_slot_info c ms sg ix pid b.hB hj ndj).1 hxF.1) low
theorem frozen_of_dirty (w : TypedWorld) {n : Nat} (hn : 1 < n) {c ms sg ix hCpi sPost} (b : TxSlotBundle c ms sg ix
      w.progId n) (slots dsS : List Nat) (hmNd : b.nonDup ⟨1, hn⟩ = true) (hmWr : metaIsWritable ms (b.key ⟨1, hn⟩)
      = true) {m : ChainAcct} (hmOld : c.accts (b.key ⟨1, hn⟩) = some m) (hmSz : m.data.size = Market.size.toNat)
    (hFoot : MemStackOr (b.sPreCpi hCpi) sPost (fun x => (DirtyDataN b slots x ∨ b.inDirtySlots dsS x) ∨ x.toNat <
      ACC_MEM_LO.toNat)) (hEq : MarketOracleFieldsEq (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)) (Market.read sPost
      (b.dataPtr 1))) (hNotMkt : ∀ j (hj : j < ms.length), j ∈ slots → j ≠ 1 → ∀ a, c.accts (ms[j]'hj).key = some a
      → ¬ IsMktAcct w.progId a) (hDs : ∀ j ∈ dsS, j < n ∧ j ≠ 1) (hDsClean : ∀ j : Fin n, j.val ∈ dsS → ∀ a b',
      c.accts (b.key j) = some a → IsMktAcct w.progId a → (commitTx c ms sg sPost).accts (b.key j) = some b' →
      MarketOracleFieldsEq (mktOf a) (mktOf b')) : Frozen w c (commitTx c ms sg sPost) :=
  fun k a b' ha hma _ hb _ => let h1Len := Nat.lt_of_lt_of_le hn b.hLen
  let hacc : b.acct ⟨1, hn⟩ = m := acctOrEmpty_eq_of_lookup hmOld
  let fM : Market.size.toNat ≤ (b.acct ⟨1, hn⟩).data.size := hacc ▸ hmSz ▸ Nat.le_refl _
  if hk1 : k = b.key ⟨1, hn⟩ then by
    subst hk1
    have hRdM1 : mktOf ((commitTx c ms sg sPost).acctOrEmpty (b.key ⟨1, hn⟩)) = Market.read sPost (b.dataPtr 1) :=
      (TxCommitFrame.readback_of_header (b := b) (i := ⟨1, hn⟩) ⟨hmNd, hmWr⟩ fun x hx => ((hFoot x fun h => h.elim
        (fun st => Nat.not_lt_of_ge (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) (Nat.le_trans
          (serializeTx_slot_info c ms sg ix w.progId b.hB h1Len (b.hNonDup ⟨1, hn⟩ hmNd)).1 hx.1)) st) (slot_avoidN b
        h1Len (b.hNonDup ⟨1, hn⟩ hmNd) (fun h => (hDs 1 h).2 rfl) ⟨hx.1, Nat.lt_of_lt_of_le hx.2
          (by change (b.slotPtr 1).toNat + 88 ≤ (b.slotPtr 1).toNat + _
              omega)⟩ (Or.inr hx.2))).trans (congrFun (serializeTxWithCpi_mem c ms sg ix w.progId hCpi)
        x)).symm).1.readStruct (svm_codec Market) fM
    rw [Option.some.inj (ha.symm.trans hmOld), ((hacc ▸ (TxBuilderAuto.readStruct b hmNd (svm_codec Market) fM).symm)
      : mktOf m = _).trans (dmp_mkt_mem (serializeTxWithCpi_mem c ms sg ix w.progId hCpi) _).symm,
      ← (by simp [Chain.acctOrEmpty, hb] : (commitTx c ms sg sPost).acctOrEmpty (b.key ⟨1, hn⟩) = b'), hRdM1]
    exact hEq
  else match Classical.em (∃ j : Fin n, j.val ∈ dsS ∧ b.key j = k) with
    | .inl ⟨j, hj, he⟩ => hDsClean j hj a b' (he ▸ ha) hma (he ▸ hb)
    | .inr hOut => let ⟨_, hb'', _, hdata, _⟩ := (accountFrame_of_avoid (pid := w.progId) (s := b.sPreCpi hCpi) b.hB
      rfl hFoot (dirty := fun k => ∃ (j : Nat) (hj : j < ms.length), j ∈ slots ++ dsS ∧ (ms[j]'hj).key = k)
      fun j hj ndj clean _ hx => slot_avoidN b hj ndj (fun h => clean ⟨_, by omega, List.mem_append_right _ h, rfl⟩)
        (inSlotHeaderOrData_sub_inSlotFull (serializeTx_slot_info c ms sg ix w.progId b.hB hj ndj).2.1 hx)
        (Or.inl fun h => clean ⟨j, hj, List.mem_append_left _ h, rfl⟩)).present k a (fun ⟨j, hj, hm, he⟩ =>
      (List.mem_append.mp hm).elim (fun hsl => if eq1 : j = 1 then (by subst eq1
                                                                       exact hk1 he.symm)
        else hNotMkt j hj hsl eq1 a (he ▸ ha) hma) (fun hds => hOut ⟨⟨j, (hDs j hds).1⟩, hds, he⟩)) ha
      Option.some.inj (hb.symm.trans hb'') ▸ mktEq_of_data_eq hdata
theorem keep_of_simple {o : LiveOp} (scope : o ∈ [.createMarket, .updateOracle, .initPortfolio, .startWindDown,
      .resolveMarket, .closeAccount, .setPortfolioMatcher]) (hDef : ∀ (w : TypedWorld) c ms sg ix sPost,
      AgaveTxBounds c ms sg ix → o.handler ACC_MEM_LO (serializeTx c ms sg ix w.progId) = .ok () sPost →
      Frozen w c (commitTx c ms sg sPost)) (w : TypedWorld) : Keeps w o := fun _ _
  (.live _ _ ms sg ix _ _ hB _ _ _ hRun _) =>
  match TypedSimpleWire.simple_default_run scope hRun with | ⟨t, hD, hEq⟩ => hEq ▸ hDef w _ ms sg ix t hB hD
theorem routeOK {c ms sg ix pid hc t} (b : AgaveTxBounds c ms sg ix)
    (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hc) = .ok () t) : ∃ o : LiveOp,
      byteArrayRead ix 0 = o.code ∧ o.handler ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hc) = .ok () t := by
  obtain ⟨op, _, _, slice, _, _, hParse, hLen, hCode, hH⟩ := dispatch_ok_exists_op run
  have hSlice : slice = ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8, UInt64.ofNat ix.size⟩ :=
    congrArg (·.2.2.1) (SvmStep.ok.inj (hParse.symm.trans
      (serializeTxWithCpi_valid_input_of_bounds c ms sg ix pid hc b).parseIxOnly_valid)).1
  subst slice
  have hByte := ChainLiveness.serializeTx_ix_readU8 c ms sg ix pid b 0 (Nat.lt_of_lt_of_le hLen (Nat.mod_le ..))
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at hByte
  exact ⟨op, hByte.symm.trans hCode, hH⟩
theorem update {c ms sg ix pid hc t} (b : AgaveTxBounds c ms sg ix) (run : SimpleOps.handleUpdateOracle ACC_MEM_LO
      (serializeTxWithCpi c ms sg ix pid hc) = .ok () t) : ∃ (u : Lifecycle.UpdateOracleAccs.Bundle c ms sg ix pid)
      (a : ChainAcct), UpdateOK c sg u.mktKey a :=
  let ⟨_, hD, _⟩ := TypedSimpleWire.simple_default_run (o := .updateOracle) (by simp) run
  let ⟨u, a, old, auth, mem, _, later, _⟩ := (AbstractSimpleSpecs.oracle_effect b hD).1
  ⟨u, a, old, auth ▸ mem, later⟩
theorem keep_of_postGen {α : Type} {codec : TypedStructCodec α} {w : TypedWorld} {c ms sg ix hCpi sPost}
    {b : TxSlotBundle c ms sg ix w.progId 7} {stSz stMagic src dst mint amount du au}
    (pre : PreGen codec b stSz stMagic) (post : PostGen codec b src dst mint amount du au hCpi sPost)
    (h1 : ∀ a b', c.accts (b.key 1) = some a → IsMktAcct w.progId a → (mktOf a).dex = w.dexKey →
      (commitTx c ms sg sPost).accts (b.key 1) = some b' → IsMktAcct w.progId b' →
      MarketOracleFieldsEq (mktOf a) (mktOf b')) : Frozen w c (commitTx c ms sg sPost) :=
  fun k a b' ha hma hdex hb hmb => if h0 : k = b.key 0 then let ⟨_, hd', _, hsz, _⟩ := post.dexCommit
    absurd ((Option.some.inj (hb.symm.trans (h0 ▸ hd')) ▸ hmb.2.1).symm.trans (hsz.trans pre.dexSize)) (by decide)
  else if h1k : k = b.key 1 then h1 a b' (h1k ▸ ha) hma hdex (h1k ▸ hb) hmb else
    let haB (j : Fin 7) (hk : k = b.key j) : b.acct j = a := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, hk ▸ ha]
    let hNe {j : Fin 7} (hj : (b.acct j).data.size = 165) : k ≠ b.key j := fun eq => absurd ((haB j eq ▸
      hj).symm.trans hma.2.1) (by decide)
    let hK22 (hT : b.key 6 = splToken2022ProgId) {j : Fin 7} (hj : j = src ∨ j = dst) (hk : k = b.key j) :=
      let ⟨_, ha', _, hd⟩ := (post.tok22Keep hT j hj (haB j hk ▸ hma.1 ▸ w.hProgNe2022)).1 a (hk ▸ ha)
      Option.some.inj ((hk ▸ hb).symm.trans ha') ▸ mktEq_of_data_eq hd
    let keepO {hs hd} := Option.some.inj (hb.symm.trans (post.others k a h0 h1k hs hd ha).choose_spec.1) ▸
      mktEq_of_data_eq (post.others k a h0 h1k hs hd ha).choose_spec.2.2
    post.tokProg.elim (fun hT => keepO (hs := hNe (post.spl hT).srcSize) (hd := hNe (post.spl hT).dstSize)) fun hT =>
      if hs : k = b.key src then hK22 hT (Or.inl rfl) hs else if hd' : k = b.key dst then hK22 hT (Or.inr rfl) hd'
      else keepO (hs := hs) (hd := hd')
theorem keep_of_mktPost {codec : TypedStructCodec Market} {w : TypedWorld} {c ms sg ix hCpi sPost}
    {b : TxSlotBundle c ms sg ix w.progId 7} {src dst mint amount du mu} (pre : PreGen codec b Market.size MAGIC_MARKET)
    (post : PostGen codec b src dst mint amount du mu hCpi sPost) (hmu : ∀ M, MarketOracleFieldsEq M (mu M))
    (hCodec : codec.readBytes = Market.readBytes) : Frozen w c (commitTx c ms sg sPost) :=
  keep_of_postGen pre post fun a b' ha _ _ hb _ => by
    obtain ⟨_, ha', _, _, hread⟩ := post.stateCommit
    cases hb.symm.trans ha'
    have hacc : b.acct 1 = a := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, ha]
    rw [hCodec] at hread
    exact (show mktOf b' = mu (mktOf a) from by simpa only [mktOf, hacc] using hread) ▸ hmu (mktOf a)
private theorem keep_of_pflPost {α} {codec : TypedStructCodec α} {w : TypedWorld} {c ms sg ix hCpi sPost}
    {b : TxSlotBundle c ms sg ix w.progId 7} {src dst mint amount du au} (pre : PreGen codec b
      portfolioLayout.totalSize MAGIC_PORTFOLIO) (post : PostGen codec b src dst mint amount du au hCpi sPost) :
    Frozen w c (commitTx c ms sg sPost) := keep_of_postGen pre post fun _ _ _ _ _ hb hmb =>
  let ⟨_, lk, _, sz, _⟩ := post.stateCommit
  absurd ((Option.some.inj (hb.symm.trans lk) ▸ hmb.2.1).symm.trans (sz.trans pre.stSize)) (by decide)
private theorem frozen_of_one {w : TypedWorld} {c c' : Chain} (target : Pubkey)
    (hUnt : ∀ k, k ≠ target → c.accts k ≠ none → c'.accts k = c.accts k)
    (hT : ∀ a b', c.accts target = some a → IsMktAcct w.progId a → (mktOf a).dex = w.dexKey →
      c'.accts target = some b' → IsMktAcct w.progId b' → MarketOracleFieldsEq (mktOf a) (mktOf b')) : Frozen w c c' :=
  fun k a b' ha hma hdex hb hmb => if hk : k = target then hT a b' (hk ▸ ha) hma hdex (hk ▸ hb) hmb else
    Option.some.inj (hb.symm.trans ((hUnt k hk (by simp [ha])).trans ha)) ▸ MarketOracleFieldsEq.refl _
theorem keep_startWindDown (w : TypedWorld) : Keeps w .startWindDown := keep_of_simple (o := .startWindDown)
  (by decide) (fun _ _ _ _ _ _ hB hRun => let ⟨b, _, _, ⟨aPost, haPost, _, _, hR⟩, hUnt⟩ :=
    (AbstractSimpleSpecs.startWindDown_effect hB hRun).1
    frozen_of_one b.mktKey (fun k hk hne => hUnt k hk (fun h => absurd h hne)) fun a b' ha _ _ hb _ => by
      rw [Option.some.inj (ha.symm.trans b.mkt_some), Option.some.inj (hb.symm.trans haPost), mktOf, mktOf, hR]
      exact ⟨rfl, rfl, rfl, rfl⟩) w
private theorem keep_of_single_pfl {w : TypedWorld} {c c' : Chain} {pflKey : Pubkey} {aPost : ChainAcct}
    (haPost : c'.accts pflKey = some aPost) (hSz : aPost.data.size = portfolioLayout.totalSize.toNat) (hUnt : ∀ k,
      k ≠ pflKey → c.accts k ≠ none → c'.accts k = c.accts k) : Frozen w c c' := frozen_of_one pflKey hUnt
  fun _ _ _ _ _ hb hmb => absurd hmb (Option.some.inj (hb.symm.trans haPost) ▸ not_mkt_of_pflSize
    (hSz.trans (congrArg UInt64.toNat portfolioLayout_totalSize)))
theorem keep_initPortfolio (w : TypedWorld) : Keeps w .initPortfolio := keep_of_simple (o := .initPortfolio)
  (by decide) (fun _ _ _ _ _ _ hB hRun => let ⟨_, _, ⟨_, haPost, _, hSz, _, _⟩, hUnt⟩ :=
    (AbstractSimpleSpecs.initPortfolio_effect hB hRun).1
    keep_of_single_pfl haPost hSz fun k hk hne => hUnt k hk (fun h => absurd h hne)) w
theorem keep_setPortfolioMatcher (w : TypedWorld) : Keeps w .setPortfolioMatcher := keep_of_simple
  (o := .setPortfolioMatcher) (by decide) (fun _ _ _ _ _ _ hB hRun => let ⟨_, _, _, _, _, _, haPost, _, hSz, _, _, hUnt⟩
    := (AbstractSimpleSpecs.setPortfolioMatcher_effect hB hRun).1
    keep_of_single_pfl haPost hSz fun k hk hne => hUnt k hk (fun h => absurd h hne)) w
local macro "pK" thm:ident op:ident fn:ident pat:term " => " p:ident q:ident : command => `(
  theorem $thm (w : TypedWorld) : Keeps w .$op := fun _ _ (.live _ _ _ _ _ _ _ hB hPol _ _ hRun _) =>
    match ($fn hB hPol w.hProgNe2022 hRun) with | $pat => keep_of_pflPost $p $q)
local macro "mK" thm:ident op:ident fn:ident pat:term " => " p:ident q:ident : command => `(
  theorem $thm (w : TypedWorld) : Keeps w .$op := fun _ _ (.live _ _ _ _ _ _ _ hB hPol _ _ hRun _) =>
    match ($fn hB hPol w.hProgNe2022 hRun) with | $pat => keep_of_mktPost $p $q (fun _ => ⟨rfl, rfl, rfl, rfl⟩) rfl)
pK keep_depositCollateral depositCollateral handleDepositCollateral_complete ⟨_, _, _, _, _, P, ⟨Q, _⟩, _, _⟩ => P Q
pK keep_withdrawCollateral withdrawCollateral handleWithdrawCollateral_complete
  ⟨_, _, _, _, _, _, P, ⟨Q, _⟩, _, _⟩ => P Q
mK keep_depositInsurance depositInsurance handleDepositInsurance_gen_noWrap ⟨_, _, _, _, _, _, P, Q, _⟩ => P Q
mK keep_withdrawInsurance withdrawInsurance handleWithdrawInsurance_gen ⟨_, _, _, _, _, _, _, _, _, P, Q⟩ => P Q
mK keep_depositBuffer depositBuffer handleDepositBuffer_gen ⟨_, _, _, _, _, _, P, Q⟩ => P Q
mK keep_withdrawBuffer withdrawBuffer handleWithdrawBuffer_gen ⟨_, _, _, _, _, _, _, _, _, P, Q⟩ => P Q
mK keep_claimReward claimReward handleClaimReward_complete ⟨_, _, _, _, _, _, _, _, _, P, ⟨Q, _⟩⟩ => P Q
theorem keep_resolveMarket (w : TypedWorld) : Keeps w .resolveMarket := keep_of_simple (o := .resolveMarket)
  (by decide) (fun w c ms sg ix sPost hB hRun => by
    obtain ⟨b, _, m, mid, hd, hm, hDl, hMkt, _, pf, hFr, _, rf4, run⟩ := (AbstractSimpleSpecs.resolveMarket_effect hB
      hRun).2
    have hFoot0 := (hFr.weaken fun _ hx => TypedSimpleWire.in_slot_dirty (dirty := [0, 1]) (i := 1) (b.allNonDup 1)
      (by decide) hm hMkt.2.1 hx).trans_same ((AbstractTradeWire1.sweepResolvedDust_frame pf run).weaken fun _ hx =>
      hx.elim (fun hdx => TypedSimpleWire.in_slot_dirty (dirty := [0, 1]) (i := 0) (b.allNonDup 0) (by decide) hd
        hDl.2.1 (inFieldSpans_inSpan pf.vd (by decide) hdx)) (fun hmk => TypedSimpleWire.in_slot_dirty
        (dirty := [0, 1]) (i := 1) (b.allNonDup 1) (by decide) hm hMkt.2.1 (inFieldSpans_inSpan pf.vm (by decide) hmk)))
    have hacc : b.tx.acct 1 = m := acctOrEmpty_eq_of_lookup hm
    refine frozen_of_dirty w (by decide) b.tx (hCpi := default) [0, 1] [] (b.allNonDup 1) b.mkt_writable hm hMkt.2.1
      (fun x hx => (hFoot0.weaken (fun _ h => Or.inl (Or.inl (dirty_liftN h))) x hx).trans (congrFun
        (serializeTxWithCpi_mem c ms sg ix w.progId default) x)) ((((hacc ▸ (TxBuilderAuto.readStruct b.tx (b.allNonDup
          1) (svm_codec Market) (Nat.le_of_eq (hacc ▸ hMkt.2.1).symm)).symm) : mktOf m = _).trans (dmp_mkt_mem
          (serializeTxWithCpi_mem c ms sg ix w.progId default) _).symm) ▸ ((rf4 ▸ ⟨rfl, rfl, rfl, rfl⟩ :
          MarketOracleFieldsEq (mktOf m) (Market.read mid b.mktData)).trans ((IdK.run (sweep_oracle_idk pf)
          (fun hk => absurd hk (by omega)) run).2.toEq pf.vm)))
      (fun _ _ mem ne a ha hma => (List.mem_cons.mp mem).elim (fun hdx => by
          subst hdx
          exact absurd ((Option.some.inj (ha.symm.trans hd) ▸ hma.2.1).symm.trans hDl.2.1) (by decide))
        (fun h1 => absurd (List.mem_singleton.mp h1) ne)) nofun nofun) w
theorem keep_initDex (w : TypedWorld) : Keeps w .initDex :=
  fun c _ (.live _ _ ms sg ix hCpi sPost hB hPol h22 _ hRun _) k a b' ha hma _ hb _ =>
  let ⟨b, _, _, _, _, _, hd, sd, _, _, _, vaultSize, _, hW4, _, hTail⟩ := AbstractSimpleSpecs.initDex_effect hB hPol
    (Or.inr ⟨w.hProgNe2022, h22⟩) (fun h => TypedSimpleWire.initDex_unpack_default h) hRun
  let hFrame := ((hW4.weaken fun _ => Or.imp_right fun hit => ⟨3, by decide, b.allNonDup 3,
    TypedSimpleWire.withinSlot_full (FrameAuto.slot_subspan (b.allNonDup 3) (by simp [FrameAuto.slotSize,
      ABI.accOwnerOffset, ABI.maxPermittedDataIncrease])) hit⟩).trans hTail).weaken (w2 := fun x => inSpan
        (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨ inSpan b.dexData Dex.size x ∨ b.tx.inDirtySlots [3] x)
      fun _ hx => hx.elim (Or.imp_right Or.inr) (Or.inr ∘ Or.inl)
  let dt := fun k => k = b.dexKey ∨ k = b.vaultPdaKey
  let ⟨_, lookup, _, data, _⟩ := (accountFrame_of_avoid hB rfl (fun x hx => (hFrame x hx).trans (congrFun
    (serializeTxWithCpi_mem c ms sg ix w.progId hCpi) x)) ((TypedSimpleWire.lamports_avoid b.tx (b.allNonDup 1)).union
      (((SlotsAvoid.of_dirtyDataSlots (b := b.tx) (dirty := dt) (slots := [0]) fun _ hi => Or.inl (congrArg b.tx.key
        (Fin.ext (List.mem_singleton.mp hi)))).mono fun _ hx => TypedSimpleWire.in_slot_dirty (i := 0) (b.allNonDup 0)
        (List.mem_singleton_self 0) hd sd hx).union (SlotsAvoid.of_dirtySlots (b := b.tx) (dirty := dt) fun _ hi =>
        Or.inr (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi))))))).present k a (fun hk => hk.elim (fun h =>
    absurd ((Option.some.inj ((h ▸ ha).symm.trans hd) ▸ hma.2.1).symm.trans sd) (by decide)) (fun h => absurd (((by
      show c.acctOrEmpty b.vaultPdaKey = a
      simp [Chain.acctOrEmpty, h ▸ ha] : b.tx.acct 3 = a) ▸ hma.2.1).symm.trans vaultSize) (by decide))) ha
  mktEq_of_data_eq (Option.some.inj (hb.symm.trans lookup) ▸ data)
end Percolator.Verify.AbstractOracleFieldSimpleOps
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOracleFieldSimpleOps."
