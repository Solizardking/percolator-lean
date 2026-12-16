/-
  Percolator.Verify.AbstractOpenOwnerSimpleVault — Open-portfolio classification for all
  eight simple and all seven vault Core operations (`open_simple_and_vault_exact_delta`,
  `open_simple_and_vault_delta`).
-/
import Percolator.Verify.AbstractOpenOwnerInitDex
import Percolator.Verify.AbstractOpenOwnerVaultOps
import Percolator.Verify.AbstractOpenOwnerKernelRules
import Percolator.Verify.AbstractOpenOwnerDelta
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractOpenOwnerSimpleVault

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator TypedChainComposition TypedCoreNoninterference TypedCoreOwnerScopedNi
open Core.Kernels Core.Kernels.Specs Core.TradeAndLiqOps
open AbstractCoreExactRules AbstractVaultSpecs AbstractSimpleSpecs AgaveAuto TxCommitFrame TypedSimpleWire
open AbstractOpenOwnerBase AbstractOpenOwnerKernelRules AbstractOpenOwnerDelta
open AbstractOpenOwnerInitDex AbstractOpenOwnerVaultKeep AbstractOpenOwnerVaultOps

/-- Exact classification of all 15 simple and vault operations for any open portfolio without owner signature. -/
theorem open_simple_and_vault_exact_delta
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pflKey : Pubkey} {sPost : SvmState} {hCpi : VerifyCpiHandler} {o : LiveOp}
    (scope : o ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio, .startWindDown,
      .resolveMarket, .closeAccount, .setPortfolioMatcher, .depositCollateral, .withdrawCollateral,
      .depositInsurance, .withdrawInsurance, .claimReward, .depositBuffer, .withdrawBuffer])
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pflKey)
    (hNoSign : ownerKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hRun : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ before after, c.accts pflKey = some before ∧
      (commitTx c metas signers sPost).accts pflKey = some after ∧
        (after = before ∨ LamportCreditOnly before after ∨
          (o = .depositCollateral ∧
            PositiveCollateralDelta before after (byteArrayReadU64 ix 1))) := by
  let Res (o' : LiveOp) (before after : ChainAcct) : Prop :=
    after = before ∨ LamportCreditOnly before after ∨
      (o' = .depositCollateral ∧ PositiveCollateralDelta before after (byteArrayReadU64 ix 1))
  have sized {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n) (i : Fin n)
      (sz : (b.acct i).data.size ≠ portfolioLayout.totalSize.toNat) : pflKey ≠ b.key i := by
    obtain ⟨a, ha, live, _⟩ := hOpen
    exact fun eq => sz ((show b.acct i = a by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← eq, ha]) ▸ live.2.1)
  have stutter {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
      {dirty : List (Fin n)} {t : SvmState} {o' : LiveOp}
      (frame : MemStackOr b.sPre t (b.inDirtySlots (dirty.map Fin.val)))
      (clean : ∀ i ∈ dirty, pflKey ≠ b.key i) :
      ∃ before after, c.accts pflKey = some before ∧
        (commitTx c metas signers t).accts pflKey = some after ∧ Res o' before after := by
    obtain ⟨before, lookup, _⟩ := hOpen
    refine ⟨before, before, lookup, open_commit_stutter b (fun x above outside => frame x fun hit =>
      hit.elim (fun h => absurd h (Nat.not_lt_of_ge (Nat.le_trans (by decide) above))) outside)
      clean lookup, Or.inl rfl⟩
  have span_dirty {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
      (i : Fin n) (nd : b.nonDup i = true) {a : ChainAcct} {sz : UInt64} {dirty : List (Fin n)}
      (member : i ∈ dirty) (ha : c.accts (b.key i) = some a) (hs : a.data.size = sz.toNat)
      {x : Ptr} (hit : inSpan (b.dataPtr i.val) sz x) : b.inDirtySlots (dirty.map Fin.val) x :=
    b.inDirtyDataSlots_sub_inDirtySlots (in_slot_dirty nd (List.mem_map_of_mem member) ha hs hit)
  have lam_dirty {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
      (i : Fin n) (nd : b.nonDup i = true) {dirty : List (Fin n)} (member : i ∈ dirty)
      {x : Ptr} (hit : inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x) :
      b.inDirtySlots (dirty.map Fin.val) x :=
    ⟨i, List.mem_map_of_mem member, nd, slot_contains_span (FrameAuto.slot_subspan nd
      (by simp [FrameAuto.slotSize, ABI.accLamportsOffset, ABI.maxPermittedDataIncrease])) hit⟩
  have vault_others {α : Type} {codec : TypedStructCodec α} {o' : LiveOp}
      {b : TxSlotBundle c metas signers ix w.progId 7} {sz magic src dst mint amount du su}
      (pre : PreGen codec b sz magic) (post : PostGen codec b src dst mint amount du su hCpi sPost)
      (keep22 : b.key 6 = splToken2022ProgId → OpenVaultSlotKeep b sPost) (ne : pflKey ≠ b.key 1) :
      ∃ before after, c.accts pflKey = some before ∧
        (commitTx c metas signers sPost).accts pflKey = some after ∧ Res o' before after := by
    have other (hs : pflKey ≠ b.key src) (hd : pflKey ≠ b.key dst) :
        ∃ before after, c.accts pflKey = some before ∧
          (commitTx c metas signers sPost).accts pflKey = some after ∧ Res o' before after := by
      obtain ⟨before, lookup, _⟩ := hOpen
      refine ⟨before, before, lookup, open_commit_stutter b (dirty := [0, 1, src, dst])
        (fun x above outside => post.frameSlots x above fun hit => outside (hit.elim
          (fun h => let ⟨i, m, nd, ins⟩ := b.inDirtyDataSlots_sub_inDirtySlots h
            ⟨i, by simpa using List.mem_append_left [src.val, dst.val] m, nd, ins⟩)
          (fun ⟨i, m, nd, ins⟩ => ⟨i, by simpa using List.mem_append_right [0, 1] m, nd, ins⟩)))
        (fun i m => by
          rcases (by simpa using m : i = 0 ∨ i = 1 ∨ i = src ∨ i = dst) with rfl | rfl | rfl | rfl
          · exact sized b 0 (pre.dexSize ▸ by decide)
          · exact ne
          · exact hs
          · exact hd) lookup, Or.inl rfl⟩
    rcases post.tokProg with hTok1 | hTok22
    · let spl := post.spl hTok1
      exact other (sized b src (spl.srcSize ▸ by decide)) (sized b dst (spl.dstSize ▸ by decide))
    · have target (j : Fin 7) (same : pflKey = b.key j) :
          ∃ before after, c.accts pflKey = some before ∧
            (commitTx c metas signers sPost).accts pflKey = some after ∧ Res o' before after := by
        obtain ⟨before, lookup, live, _⟩ := hOpen
        have read : b.acct j = before := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← same, lookup]
        have j0 : j ≠ 0 := fun eq => sized b 0 (pre.dexSize ▸ by decide) (same.trans (congrArg b.key eq))
        have j1 : j ≠ 1 := fun eq => ne (same.trans (congrArg b.key eq))
        exact ⟨before, before, lookup, same ▸ open_commit_preserved_slot b j ((keep22 hTok22).1 j)
          (same ▸ lookup) ((keep22 hTok22).2 j j0 j1 (read ▸ live.1 ▸ w.hProgNe2022)), Or.inl rfl⟩
      by_cases hs : pflKey = b.key src
      · exact target src hs
      · by_cases hd : pflKey = b.key dst
        · exact target dst hd
        · exact other hs hd
  by_cases hs : o ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio, .startWindDown,
      .resolveMarket, .closeAccount, .setPortfolioMatcher]
  · by_cases init : o = .initDex
    · subst o
      obtain ⟨b, _, _, _, _, _, hd, sd, _, _, _, vsz, _, mem, _, tail⟩ :=
        initDex_effect hB hPol (Or.inr ⟨w.hProgNe2022, h22⟩) (fun h => initDex_unpack_default h) hRun
      have inside : FrameAuto.WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
        FrameAuto.slot_subspan (b.allNonDup 3)
          (by simp [FrameAuto.slotSize, ABI.accOwnerOffset, ABI.maxPermittedDataIncrease])
      by_cases payer : pflKey = b.tx.key 1
      · obtain ⟨before, lookup, live, _⟩ := id hOpen
        have payerSize : (b.tx.acct 1).data.size = portfolioLayout.totalSize.toNat :=
          (show b.tx.acct 1 = before by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← payer, lookup]) ▸ live.2.1
        refine stutter b.tx (dirty := [0, 3])
          ((open_initDex_payer_stutter b payerSize hPol w.hProgNe2022 h22 hRun).weaken fun _ hit => hit.elim
            (fun vault => ⟨3, by simp, b.allNonDup 3, slot_contains_span inside vault⟩)
            (span_dirty b.tx 0 (b.allNonDup 0) (by simp) hd sd)) fun i m => ?_
        rcases (by simpa using m : i = 0 ∨ i = 3) with rfl | rfl
        · exact openPfl_ne_of_size hOpen hd (sd ▸ by decide)
        · exact sized b.tx 3 (vsz ▸ by decide)
      · refine stutter b.tx (dirty := [0, 1, 3])
          ((mem.trans tail).weaken fun _ hit => hit.elim
            (fun h => h.elim (lam_dirty b.tx 1 (b.allNonDup 1) (by simp))
              (fun vault => ⟨3, by simp, b.allNonDup 3, slot_contains_span inside vault⟩))
            (span_dirty b.tx 0 (b.allNonDup 0) (by simp) hd sd)) fun i m => ?_
        rcases (by simpa using m : i = 0 ∨ i = 1 ∨ i = 3) with rfl | rfl | rfl
        · exact openPfl_ne_of_size hOpen hd (sd ▸ by decide)
        · exact payer
        · exact sized b.tx 3 (vsz ▸ by decide)
    · obtain ⟨t, run, commit⟩ := simple_default_run (by simpa [List.mem_cons, init] using hs) hRun
      rw [← commit]
      cases o
      all_goals simp at hs
      all_goals try contradiction
      case initPortfolio =>
        obtain ⟨a, ha, live, _⟩ := hOpen
        obtain ⟨⟨b, _, _, others⟩, fresh⟩ := initPortfolio_effect hB run
        have ne : pflKey ≠ b.pflKey := fun eq =>
          let ⟨_, hold, _, zero, _⟩ := fresh b
          (by decide : MAGIC_PORTFOLIO ≠ 0) (live.2.2.symm.trans (Option.some.inj ((eq ▸ ha).symm.trans hold) ▸ zero))
        exact ⟨a, a, ha, (others pflKey ne (fun m => by simp [ha] at m)).trans ha, Or.inl rfl⟩
      case setPortfolioMatcher =>
        obtain ⟨a, ha, _, _, owner⟩ := hOpen
        obtain ⟨⟨b, _, hold, own, signed, _, _, _, _, _, _, others⟩, _⟩ := setPortfolioMatcher_effect hB run
        have ne : pflKey ≠ b.pflKey := fun eq =>
          hNoSign ((owner.symm.trans (Option.some.inj ((eq ▸ ha).symm.trans hold) ▸ own)) ▸ signed)
        exact ⟨a, a, ha, (others pflKey ne (fun m => by simp [ha] at m)).trans ha, Or.inl rfl⟩
      case createMarket =>
        obtain ⟨b, _, _, hd, hm, live, sz, _, _, _, mem, _⟩ := createMarket_effect hB run
        refine stutter b.tx (dirty := [0, 1]) (mem.weaken fun _ hit => hit.elim
          (span_dirty b.tx 0 (b.allNonDup 0) (by simp) hd live.2.1)
          (span_dirty b.tx 1 (b.allNonDup 1) (by simp) hm sz)) fun i m => ?_
        rcases (by simpa using m : i = 0 ∨ i = 1) with rfl | rfl
        · exact openPfl_ne_of_size hOpen hd (live.2.1 ▸ by decide)
        · exact openPfl_ne_of_size hOpen hm (sz ▸ by decide)
      case updateOracle =>
        obtain ⟨b, a, ha, _⟩ := (oracle_effect hB run).1
        obtain ⟨_, sz, _, _, _, mem⟩ := (oracle_effect hB run).2 b a ha
        exact stutter b.tx (dirty := [0]) (mem.weaken fun _ => span_dirty b.tx 0 (b.allNonDup 0) (by simp) ha sz)
          fun _ m => List.mem_singleton.mp m ▸ openPfl_ne_of_size hOpen ha (sz ▸ by decide)
      case startWindDown =>
        obtain ⟨b, _, _, _, _⟩ := (startWindDown_effect hB run).1
        exact stutter b.tx (dirty := [0])
          (((startWindDown_effect hB run).2 b).weaken fun _ =>
            span_dirty b.tx 0 (b.allNonDup 0) (by simp) b.mkt_some b.mkt_size)
          fun _ m => List.mem_singleton.mp m ▸ openPfl_ne_of_size hOpen b.mkt_some (b.mkt_size ▸ by decide)
      case resolveMarket =>
        obtain ⟨b, _, _, _, hd, hm, live, market, _, pf, mem, _, _, tail⟩ := (resolveMarket_effect hB run).2
        have writes := (AbstractTradeWire1.sweepResolvedDust_frame pf tail).weaken fun _ hit =>
          hit.imp (Core.Kernels.Specs.inFieldSpans_inSpan pf.vd (by decide))
            (Core.Kernels.Specs.inFieldSpans_inSpan pf.vm (by decide))
        refine stutter b.tx (dirty := [0, 1]) (((mem.weaken fun _ => Or.inr).trans_same writes).weaken fun _ hit =>
          hit.elim (span_dirty b.tx 0 (b.allNonDup 0) (by simp) hd live.2.1)
            (span_dirty b.tx 1 (b.allNonDup 1) (by simp) hm market.2.1)) fun i m => ?_
        rcases (by simpa using m : i = 0 ∨ i = 1) with rfl | rfl
        · exact openPfl_ne_of_size hOpen hd (live.2.1 ▸ by decide)
        · exact openPfl_ne_of_size hOpen hm (market.2.1 ▸ by decide)
      case closeAccount =>
        obtain ⟨b, signed, ne, kind, wi, wj, _, _, sizes, len, fits, tail⟩ := closeAccount_effect hB run
        have clean : pflKey ≠ b.accKey := fun eq => by
          obtain ⟨a, ha, live, _, owner⟩ := hOpen
          simp only [Chain.acctOrEmpty, ← eq, ha] at kind
          rcases kind with ⟨_, own⟩ | ⟨magic, _⟩
          · exact hNoSign ((owner.symm.trans own) ▸ signed)
          · exact (by decide : MAGIC_PORTFOLIO ≠ MAGIC_MARKET) (live.2.2.symm.trans magic)
        obtain ⟨⟨_, dst, _, committed, _, amount⟩, _, mem, lam, _⟩ :=
          closeTail b.tx b.acc_nonDup b.dest_canon_nonDup
            (fun eq => ne ((congrArg b.tx.key eq).trans b.dest_canon_key)) wi wj len fits
            (sizes.elim (fun eq => eq ▸ by decide) (fun eq => eq ▸ by decide)) b.dest_canon_key tail
        by_cases dest : pflKey = b.destKey
        · obtain ⟨before, lookup, _⟩ := hOpen
          have avoidData : SlotsAvoid c metas signers (· ≠ pflKey) (b.tx.inDirtyDataSlots [0]) :=
            SlotsAvoid.of_dirtyDataSlots fun i m => by
              have eq : i = 0 := Fin.ext (List.mem_singleton.mp m)
              subst i
              exact clean.symm
          have avoid := avoidData.union
            ((lamports_avoid b.tx b.dest_canon_nonDup).union (lamports_avoid b.tx b.acc_nonDup))
          obtain ⟨after, found, owner, data, _⟩ :=
            (AgaveAuto.accountFrame_of_avoid hB rfl (mem.trans lam) avoid).present pflKey before (by simp) lookup
          have equal : after = dst := Option.some.inj (found.symm.trans (dest ▸ committed))
          have old : c.acctOrEmpty b.destKey = before := acctOrEmpty_eq_of_lookup (dest ▸ lookup)
          change dst.lamports.toNat =
            (c.acctOrEmpty b.accKey).lamports.toNat + (c.acctOrEmpty b.destKey).lamports.toNat at amount
          rw [← equal, old] at amount
          exact ⟨before, after, lookup, found, Or.inr (Or.inl ⟨data, owner, UInt64.le_iff_toNat_le.mpr (by omega)⟩)⟩
        · refine stutter b.tx (dirty := [0, b.destCanon]) ((mem.trans lam).weaken fun _ hit => hit.elim
            (fun ⟨i, m, nd, ins⟩ => by
              have eq : i = 0 := Fin.ext (List.mem_singleton.mp m)
              subst i
              exact b.tx.inDirtyDataSlots_sub_inDirtySlots ⟨0, by simp, nd, ins⟩)
            (fun h => h.elim (lam_dirty b.tx b.destCanon b.dest_canon_nonDup (by simp))
              (lam_dirty b.tx 0 b.acc_nonDup (by simp)))) fun i m => ?_
          rcases (by simpa using m : i = 0 ∨ i = b.destCanon) with rfl | rfl
          · exact clean
          · exact fun eq => dest (eq.trans b.dest_canon_key)
  · have scope : o ∈ [.depositCollateral, .withdrawCollateral, .depositInsurance, .withdrawInsurance,
        .claimReward, .depositBuffer, .withdrawBuffer] :=
      (List.mem_append.mp (scope : o ∈
        [.initDex, .createMarket, .updateOracle, .initPortfolio, .startWindDown,
          .resolveMarket, .closeAccount, .setPortfolioMatcher] ++
        [.depositCollateral, .withdrawCollateral, .depositInsurance, .withdrawInsurance,
          .claimReward, .depositBuffer, .withdrawBuffer])).resolve_left hs
    have other {b : TxSlotBundle c metas signers ix w.progId 7} {src dst mint amount du su}
        (pre : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
        (post : PostGen (svm_codec Market) b src dst mint amount du su hCpi sPost)
        (keep22 : b.key 6 = splToken2022ProgId → OpenVaultSlotKeep b sPost) :=
      vault_others (o' := o) pre post keep22 (sized b 1 (pre.stSize ▸ by decide))
    cases o
    all_goals simp at scope
    case depositInsurance =>
      obtain ⟨b, _, _, _, _, _, pre, post, _⟩ := handleDepositInsurance_gen_noWrap hB hPol w.hProgNe2022 hRun
      exact other pre post (fun tok => open_depositInsurance_keep b h22 tok hRun)
    case withdrawInsurance =>
      obtain ⟨b, _, _, _, _, _, _, _, _, pre, post⟩ := handleWithdrawInsurance_gen hB hPol w.hProgNe2022 hRun
      exact other pre post (fun tok => open_withdrawInsurance_keep b h22 tok hRun)
    case depositBuffer =>
      obtain ⟨b, _, _, _, _, _, pre, post⟩ := handleDepositBuffer_gen hB hPol w.hProgNe2022 hRun
      exact other pre post (fun tok => open_depositBuffer_keep b h22 tok hRun)
    case withdrawBuffer =>
      obtain ⟨b, _, _, _, _, _, _, _, _, pre, post⟩ := handleWithdrawBuffer_gen hB hPol w.hProgNe2022 hRun
      exact other pre post (fun tok => open_withdrawBuffer_keep b h22 tok hRun)
    case claimReward =>
      obtain ⟨b, _, _, _, _, _, _, _, _, pre, post, _⟩ := handleClaimReward_complete hB hPol w.hProgNe2022 hRun
      exact other pre post (fun tok => open_claimReward_keep b h22 tok hRun)
    case withdrawCollateral =>
      obtain ⟨b, _, _, _, _, _, pre, post, _, _, _, _⟩ := handleWithdrawCollateral_complete hB hPol w.hProgNe2022 hRun
      obtain ⟨_, lookup, _, _, owner⟩ := hOpen
      obtain ⟨_, _, ne⟩ := withdrawCollateral_nonowner_impossible hB hPol w.hProgNe2022 lookup owner hNoSign hRun
      exact vault_others pre post.1 (fun tok => open_withdrawCollateral_keep b pre h22 tok hRun) (Ne.symm ne)
    case depositCollateral =>
      obtain ⟨b, _, _, _, _, pre, post, _, _⟩ := handleDepositCollateral_complete_noWrap hB hPol w.hProgNe2022 hRun
      by_cases eq : pflKey = b.key 1
      · obtain ⟨b', after, committed, credit⟩ := depositCollateral_exact_delta hB hPol w.hProgNe2022 hRun
        obtain ⟨before, lookup, _⟩ := hOpen
        have eq' : pflKey = b'.key 1 := eq
        have read : b'.acct 1 = before := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← eq', lookup]
        exact ⟨before, after, lookup, eq' ▸ committed, Or.inr (Or.inr ⟨rfl, read ▸ credit⟩)⟩
      · exact vault_others pre post.1 (fun tok => open_depositCollateral_keep b h22 tok hRun) eq

/-- Direct open-portfolio classification for all eight simple and all seven vault operations. -/
theorem open_simple_and_vault_delta
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pflKey : Pubkey} {sPost : SvmState} {hCpi : VerifyCpiHandler} {o : LiveOp}
    {allowMatcher : Bool}
    (scope : o ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio, .startWindDown,
      .resolveMarket, .closeAccount, .setPortfolioMatcher, .depositCollateral, .withdrawCollateral,
      .depositInsurance, .withdrawInsurance, .claimReward, .depositBuffer, .withdrawBuffer])
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pflKey)
    (hNoSign : ownerKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hRun : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ before after, c.accts pflKey = some before ∧
      (commitTx c metas signers sPost).accts pflKey = some after ∧
        OpenPortfolioRuleDeltaWith allowMatcher before after := by
  obtain ⟨before, after, hPre, hPost, hRes⟩ :=
    open_simple_and_vault_exact_delta scope hOpen hNoSign hB hPol h22 hRun
  exact ⟨before, after, hPre, hPost, hRes.elim .stutter (fun h => h.elim .lamportCreditOnly
    fun ⟨_, hc⟩ => .unsignedDeposit _ hc)⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenOwnerSimpleVault."
end Percolator.Verify.AbstractOpenOwnerSimpleVault
