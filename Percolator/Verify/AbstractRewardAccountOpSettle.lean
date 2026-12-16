import Percolator.Verify.AbstractRewardAccountOpBid

/-!
Complete invariant preservation for Op 3 (`settleEpoch`), covering both SPL burn
and native wSOL sink execution.
-/
namespace Percolator.Verify.AbstractRewardAccountOpSettle

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardTraceInv Percolator.Verify.AbstractRewardFullTrace
open Percolator.Verify.TypedRewardCompiledTrace Percolator.Verify.AbstractRewardClaimTail
open Percolator.Verify.AbstractRewardClaimExists Percolator.Verify.AbstractRewardSettleAndTrace
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardAccountComplete
open Percolator.Verify.AbstractRewardAccountNativePost Percolator.Verify.AbstractRewardAccountBurnSettle
open Percolator.Verify.AbstractRewardAccountNativeSettle Percolator.Verify.AbstractRewardAccountOpStart

/-- Runtime inputs for native settlement, including the raw CPI writeback prerequisites. -/
structure CompiledNativeSettleInput (s : SvmState) (l : Layout) (ep au tm tp sink : AccountView) where
  entry : DispatchAt ACC_MEM_LO s l.cfg 3
  c1 : AccountView.nextCursor l.cfg s = .ok ep s
  c2 : AccountView.nextCursor ep s = .ok au s
  c3 : AccountView.nextCursor au s = .ok l.targetEscrow s
  c4 : AccountView.nextCursor l.targetEscrow s = .ok tm s
  c5 : AccountView.nextCursor tm s = .ok tp s
  guards : SettleGuards s entry.n l.cfg ep au l.targetEscrow tm tp entry.pid
  geometry : GeoS l.cfg ep au l.targetEscrow tm tp sink
  core : SettleCore s l.cfg ep l.targetEscrow tm tp
  positive : 0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
  mode : s.readU8 (l.cfg.dataPtr + RewOff.burnMode) ≠ 0
  native : s.readU32 (l.targetEscrow.dataPtr + 109) ≠ 0
  handler : s.cpiHandler = defaultCpiHandler
  staging : ∀ z : SvmState, StackRoom z 457 →
    (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = s.mem x) → TailMeta s z →
    Nonempty (NativeSyscallStage s z entry.n l.cfg ep l.targetEscrow tm tp au sink
      (s.readU64 (ep.dataPtr + EpochOff.totalBids)) (s.readU8 (l.cfg.dataPtr + RewOff.pdaBump)))

/-- Both settlement paths are specified by execution inputs, without a post-state certificate. -/
inductive CompiledDbSettleInput (s : SvmState) (l : Layout) (ep au tm tp sink : AccountView) : Prop
  | spl (inputs : CompiledSettleInput ACC_MEM_LO s l ep au tm tp sink)
  | native (inputs : CompiledNativeSettleInput s l ep au tm tp sink)

/-- Actual compiled execution determines the settlement effect in either runtime mode. -/
theorem compiledDbSettle_effect {s t : SvmState} {l : Layout} {ep au tm tp sink : AccountView}
    (h : RewardTraceInv l s) (inputs : CompiledDbSettleInput s l ep au tm tp sink)
    (run : RewardModule.dispatch ACC_MEM_LO s = .ok () t) :
    SettlePost l.cfg ep l.targetEscrow tm sink s t ∨
      SettlePostNative l.cfg ep l.targetEscrow tm sink s t := by
  cases inputs with
  | spl i =>
    exact Or.inl (compiled_settle_discharge h i.entry i.active i.c1 i.c2
      i.c3 i.c4 i.c5 i.guards i.geometry i.accounts i.ready run).1
  | native i =>
    obtain ⟨post, ex, ef⟩ := settleEpoch_dispatch_wsol_sink
      i.entry.parse i.c1 i.c2 i.c3 i.c4 i.c5 i.guards i.geometry i.core i.entry.len i.entry.op
      i.positive i.mode i.native i.handler i.staging
    cases ex.symm.trans run
    exact Or.inr ef

private theorem nativeSettle_preserves {l : Layout} {ep esc tm sink : AccountView} {s t : SvmState}
    (h : RewardTraceInv l s) (active : l.activeEpoch = some ep)
    (post : SettlePostNative l.cfg ep esc tm sink s t) (f : SettleFrame l ep s t) :
    RewardTraceInv (l.settle ep) t := by
  have ac := h.activeAccounting ep active
  let e := readEpoch s ep l.activeReceipts
  let paid := epochQuotePaidNat e.quotePot e.totalBids e.virtBids
  have paidLe : paid ≤ e.quotePot := (epochQuotePaid_le_pot _ _ _).1
  have eq : readEpoch t ep l.activeReceipts = { e with quotePaid := paid } := by
    have rs : l.activeReceipts.map (fun r => (t.readU64 (r.dataPtr + BidOff.amount)).toNat) =
        l.activeReceipts.map (fun r => (s.readU64 (r.dataPtr + BidOff.amount)).toNat) :=
      List.map_congr_left fun r hr => by rw [f.receipts r hr]
    dsimp only [e, paid]
    unfold readEpoch
    rw [f.pot, f.total, f.virt, post.2.1, post.2.2.2.2.2.2.2.2.1, post.2.2.2.2.2.2.2.2.2.1, rs]
  have ei : (readEpoch t ep l.activeReceipts).Inv := by
    rw [eq]
    have sum := ac.2.2.2
    have bound := (batch_solvency_all_bidders_claimable e.quotePot e.virtBids e.unclaimed).1
    rw [sum] at bound
    exact ⟨rfl, ac.2.1.symm ▸ sum.symm ▸ Nat.zero_add _, ac.2.2.1.symm ▸ (Nat.zero_add _).symm ▸ bound⟩
  have rem : (readEpoch t ep l.activeReceipts).remaining = paid := by
    rw [eq]
    change paid - e.claimedQuote = paid
    rw [ac.2.2.1, Nat.sub_zero]
  refine ⟨?_, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
    fun _ => UInt64.toNat_inj.mp post.2.2.1, ?_, ?_⟩
  · change (t.readU64 (l.cfg.dataPtr + RewOff.activeQuote)).toNat +
        (t.readU64 (l.cfg.dataPtr + RewOff.rolloverQuote)).toNat +
        (t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat ≤ (splBalance t l.quoteVault).toNat
    rw [post.2.2.1, post.2.2.2.1, post.2.2.2.2.1, f.quote]
    have q := h.quoteBacking
    have pot := ac.1
    dsimp only [e, paid, readEpoch] at paidLe
    dsimp only [readEpoch] at pot
    omega
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨ei, post.1⟩
    · rw [f.old.data p hp, f.old.flag p hp]
      exact h.epochs p hp
  · change (readEpoch t ep l.activeReceipts).remaining + l.liability t ≤
      (t.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat
    rw [rem, f.old.liability, post.2.2.2.2.1]
    have old := h.pendingBacking
    change paid + l.liability s ≤ (s.readU64 (l.cfg.dataPtr + RewOff.pendingClaims)).toNat + paid
    omega

/-- Compiled settlement moves every active receipt intact to the settled epoch, for SPL burn
and native wSOL sink execution, including custody under token and lamport debits. -/
theorem complete_op3_settleEpoch_preserves {authPda epKey mintKey sinkKey : Pubkey}
    {L : RewardDbLayout} {c d : AccountDb} {tx : RewardDbTxn} {post : SvmState}
    {view : Pubkey → AccountView} {au tp : AccountView} (inv : CompleteRewardDbInv authPda L c)
    (active : L.activeEpoch? = some epKey)
    (inputs : CompiledDbSettleInput (tx.serialize L c) (L.atViews view)
      (view epKey) au (view mintKey) tp (view sinkKey))
    (run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) = .ok () post)
    (committed : d = commitTx c tx.metas tx.signers post)
    (frame : SettleFrame (L.atViews view) (view epKey) (tx.serialize L c) post)
    (before : RewardDbReadback L c view (tx.serialize L c))
    (after : RewardDbReadback (L.settle epKey) d view post)
    (owners : ∀ key, dbOwner d key = dbOwner c key)
    (foreign : ∀ key ∈ [mintKey, sinkKey], dbOwner c key ≠ L.progId)
    (footprint : ∀ key, key ≠ L.cfgKey → key ≠ epKey → key ≠ L.targetEscrowKey →
      key ∉ [mintKey, sinkKey] → dbData d key = dbData c key)
    (cfgFrame : ∀ off : Nat, off < 344 →
      byteArrayRead (dbData d L.cfgKey) off = byteArrayRead (dbData c L.cfgKey) off)
    (quoteFrame : dbData d L.quoteVaultKey = dbData c L.quoteVaultKey)
    (epochFrame : ∀ off : Nat, off ≠ 4 → (off < 72 ∨ 80 ≤ off) →
      byteArrayRead (dbData d epKey) off = byteArrayRead (dbData c epKey) off)
    (targetFrame : ∀ off : Nat, (off < 64 ∨ 72 ≤ off) →
      byteArrayRead (dbData d L.targetEscrowKey) off = byteArrayRead (dbData c L.targetEscrowKey) off) :
    CompleteRewardDbInv authPda (L.settle epKey) d := by
  have effect := compiledDbSettle_effect (inv.accounting.atViews before) inputs run
  have cfgPrefix := fun off h => cfgFrame off (by omega)
  have cfgWord := prefixWord L.cfgKey 344 cfgPrefix
  have epWord (off : UInt64) (lo : 8 ≤ off.toNat) (hi : off.toNat + 8 ≤ 72) :
      dbWord d epKey off = dbWord c epKey off :=
    byteArrayReadU64_eq_of_bytes fun i _ => epochFrame (off.toNat + i) (by omega) (Or.inl (by omega))
  have epCfg : dbPubkey d epKey EpochOff.cfg = dbPubkey c epKey EpochOff.cfg := by
    simp only [dbPubkey]
    rw [epWord _ (by decide) (by decide), epWord _ (by decide) (by decide),
      epWord _ (by decide) (by decide), epWord _ (by decide) (by decide)]
  have epMagic : (dbWord d epKey EpochOff.magic).toUInt32 = (dbWord c epKey EpochOff.magic).toUInt32 :=
    magic_eq_of_bytes4 epKey fun i _ => epochFrame i (by omega) (Or.inl (by omega))
  have oldActive := inv.epochs.active epKey active
  have receipt rc ep epId : RewardReceiptBound (L.settle epKey) d rc ep epId ↔ RewardReceiptBound L c rc ep epId := by
    by_cases hCfg : rc = L.cfgKey
    · subst rc
      exact receiptBound_iff_of_badMagic (not_magic_bid inv.epochs.cfgMagic)
        (not_magic_bid ((congrArg UInt64.toUInt32 (cfgWord RewOff.magic (by decide))).trans inv.epochs.cfgMagic))
    by_cases hEp : rc = epKey
    · subst rc
      exact receiptBound_iff_of_badMagic (not_magic_bid oldActive.2.1) (not_magic_bid (epMagic.trans oldActive.2.1))
    by_cases token : rc = L.targetEscrowKey ∨ rc ∈ [mintKey, sinkKey]
    · exact receiptBound_iff_of_foreign rfl (owners _) (token.elim (· ▸ inv.vault_owners.2) (foreign rc))
    exact receiptBound_iff_of_data rfl rfl (owners _)
      (footprint rc hCfg hEp (fun h => token (Or.inl h)) (fun h => token (Or.inr h)))
  have settledData (p : Pubkey × List Pubkey) (m : p ∈ L.settledEpochs) : dbData d p.1 = dbData c p.1 :=
    let old := inv.epochs.settled p m
    epoch_data_of_footprint inv old.1 old.2.1 fun hCfg _ hT =>
      footprint p.1 hCfg (fun h => oldActive.2.2.2.2.1 (List.mem_map.mpr ⟨p, m, h⟩))
        hT (fun ext => foreign p.1 ext old.1)
  have binding := binding_rebuild inv.accounting.binding owners none [] ((epKey, L.activeReceipts) :: L.settledEpochs)
    (fun _ m => nomatch m)
    (fun p m => (List.mem_cons.mp m).elim (· ▸ inv.accounting.binding.activeOwner epKey active)
      (inv.accounting.binding.settledOwner p))
    (fun rc m => by
      simp only [List.nil_append, List.flatMap_cons] at m
      exact inv.accounting.binding.receiptOwner rc m)
    (fun off h => cfgFrame off (by omega))
  have shape : RewardDbShape (L.settle epKey) :=
    ⟨by simpa only [RewardDbLayout.settle, Option.toList_none, List.nil_append, List.map_cons, List.nodup_cons]
        using And.intro oldActive.2.2.2.2.1 inv.epochs.settledDistinct,
      by simpa only [RewardDbLayout.receipts, RewardDbLayout.settle, List.nil_append, List.flatMap_cons]
        using inv.accounting.receiptDistinct, fun _ => rfl⟩
  have traceAccounting : RewardTraceInv ((L.settle epKey).atViews view) post :=
    have ha : (L.atViews view).activeEpoch = some (view epKey) := by
      simp only [RewardDbLayout.atViews, active, Option.map_some]
    effect.elim (fun b => settle_preserves (inv.accounting.atViews before) ha b frame)
      (fun n => nativeSettle_preserves (inv.accounting.atViews before) ha n frame)
  have accounting : RewardDbInv (L.settle epKey) d := by
    rw [committed] at after binding ⊢
    exact RewardDbInv.of_atViews traceAccounting after shape binding
  have epId := epWord EpochOff.epochId (by decide) (by decide)
  refine ⟨accounting, ⟨(fun _ m => nomatch m), (fun _ m => nomatch m), (fun _ => rfl), ?_, ?_, ?_⟩,
    ⟨(congrArg UInt64.toUInt32 (cfgWord RewOff.magic (by decide))).trans inv.epochs.cfgMagic,
      (fun _ m => nomatch m), ?_,
      by
        simpa only [RewardDbLayout.settle, List.map_cons, List.nodup_cons]
          using And.intro oldActive.2.2.2.2.1 inv.epochs.settledDistinct⟩,
    custody_rebuild inv.custody none [] ((epKey, L.activeReceipts) :: L.settledEpochs) (owners _)
      (fun off h => cfgFrame off (by omega)) (fun _ _ => by rw [quoteFrame]) targetFrame⟩
  · intro p member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨(List.nodup_append.mp inv.accounting.receiptDistinct).1,
        fun rc => (inv.receipts.active epKey active rc).trans (epId ▸ (receipt rc epKey _).symm)⟩
    · exact ⟨(inv.receipts.settled p member).1, fun rc => (inv.receipts.settled p member).2 rc |>.trans
        ((show dbWord d p.1 EpochOff.epochId = dbWord c p.1 EpochOff.epochId by
          simp only [dbWord, settledData p member]) ▸ (receipt rc p.1 _).symm)⟩
  · intro p member rc epId h
    rcases List.mem_cons.mp member with rfl | member
    · exact inv.receipts.activeComplete epKey active rc epId ((receipt rc epKey epId).mp h)
    · exact inv.receipts.settledComplete p member rc epId ((receipt rc p.1 epId).mp h)
  · exact fun ep _ untracked rc epId h => inv.receipts.untracked ep
      (fun same => untracked ((Option.some.inj (active.symm.trans same)) ▸ List.mem_cons_self))
      (fun m => untracked (List.mem_cons_of_mem _ m)) rc epId ((receipt rc ep epId).mp h)
  · intro p member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨(owners _).trans oldActive.1, epMagic.trans oldActive.2.1, epCfg.trans oldActive.2.2.1,
        ((accounting.epochs (epKey, L.activeReceipts) List.mem_cons_self).2 ▸ by decide)⟩
    · simpa only [RewardDbLayout.settle, dbWord, dbPubkey, dbByte, settledData p member, owners]
        using inv.epochs.settled p member

end Percolator.Verify.AbstractRewardAccountOpSettle

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardAccountOpSettle."
