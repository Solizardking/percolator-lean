import Percolator.Verify.AbstractShareLedgerVaultDepositD
namespace Percolator.Verify.AbstractShareLedgerVaultDeposit
open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerVault
open Percolator.Verify.AbstractShareLedgerVaultOps LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.LinkedCpiAuto (SwapCpiFree)
theorem deposit_spot_config {vData ctx : Ptr} {isWithdraw : Bool} {pfl perc : AccountView} {s t : SvmState}
    (room : 40 ≤ s.stackSp.toNat)
    (run : pvCheckDepositSpotAligned vData pfl perc ctx isWithdraw s = .ok () t) : DepositCfg s t := by
  haveI : ∀ cur rem, SvmPeel.PureOp (pvSkipAccounts cur rem) := fun cur rem => ⟨deposit_skip_pure cur rem⟩
  unfold pvCheckDepositSpotAligned at run
  svm_symexec +split run using [PercolatorVault.requireNonDup, OracleAdapter.getClockSlotAndTs]
  all_goals try exact room
  · have tail := deposit_pairs_config run
    have clock := deposit_clock_config hclock
    simpa only [DepositCfg, hs₁, SymExec.withStackSp] using And.intro (tail.1.trans clock.1) (tail.2.trans clock.2)
  · subst t
    exact ⟨rfl, rfl⟩
private theorem deposit_nav_full_step {β : Type} {f : (UInt64 × UInt64) → SolanaM β} {r : β}
    {data ctx slot : UInt64} {pfl perc : AccountView} {s t : SvmState}
    (room : 192 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (ctxEq : ctx = s.stackSp)
    (run : (loadFreshPvNav data pfl perc ctx slot 1 >>= f) s = .ok r t) :
    ∃ q u, loadFreshPvNav data pfl perc ctx slot 1 s = .ok q u ∧
      SymExec.SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u 192 ∧
      DepositCfg s u ∧ u.readU64 (ctx + 16) = s.readU64 (ctx + 16) ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have effect := vault_nav_stack room hi head
  have limit : STACK_MEM_HI.toNat + 24 < 2 ^ 64 := by decide
  have nw : (s.stackSp + 16).toNat = s.stackSp.toNat + 16 := u64_add_toNat_noWrap (by
    change s.stackSp.toNat + 16 < 2 ^ 64
    omega)
  refine ⟨q, u, head, effect.1, effect.2, deposit_nav_config head,
    effect.1.readU64_preserved (by
      rw [ctxEq, nw]
      omega) (by
      rw [ctxEq, nw]
      change s.stackSp.toNat + 16 + 8 ≤ 2 ^ 64
      omega) (fun _ _ hit => hit), tail⟩
private theorem deposit_spot_full_step {β : Type} {f : Unit → SolanaM β} {r : β}
    {data ctx : UInt64} {pfl perc : AccountView} {s t : SvmState}
    (room : 2080 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (count : (s.readU64 (ctx + 16)).toNat ≤ 255)
    (run : (pvCheckDepositSpotAligned data pfl perc ctx false >>= f) s = .ok r t) :
    ∃ u, pvCheckDepositSpotAligned data pfl perc ctx false s = .ok () u ∧
      SymExec.SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u 2080 ∧
      DepositCfg s u ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have effect := deposit_spot_stack room hi count head
  exact ⟨u, head, effect.1, effect.2, deposit_spot_config (by omega) head, tail⟩
theorem deposit_count_bound {data : Ptr} {pfl : AccountView} {n count : UInt64} {s t : SvmState}
    (bound : n.toNat ≤ 255) (enough : 10 ≤ n.toNat)
    (run : pvDepositMktCount data pfl n s = .ok count t) : count.toNat ≤ 255 := by
  unfold pvDepositMktCount at run
  svm_symexec +split run
  · subst count
    rw [u64_sub_toNat_noWrap (by
      change 10 ≤ n.toNat
      exact enough)]
    change n.toNat - 10 ≤ 255
    omega
  · subst count
    have lower := UInt64.le_iff_toNat_le.mp hreq_2.1
    rw [UInt64.toNat_shiftRight, u64_sub_toNat_noWrap (by
      change 11 ≤ n.toNat
      change 13 ≤ n.toNat at lower
      omega)]
    change (n.toNat - 11) / 2 ≤ 255
    omega
theorem deposit_count_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {data : Ptr} {pfl : AccountView} {n : UInt64} {s t : SvmState} (bound : n.toNat ≤ 255) (enough : 10 ≤ n.toNat)
    (run : (pvDepositMktCount data pfl n >>= f) s = .ok r t) :
    ∃ count, count.toNat ≤ 255 ∧ f count s = .ok r t := by
  obtain ⟨count, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have pureOp : PureM (pvDepositMktCount data pfl n) := by
    unfold pvDepositMktCount
    exact SvmPeel.PureOp.pureM
  exact ⟨count, deposit_count_bound bound enough head, (pureOp s count u head) ▸ tail⟩
private theorem deposit_prefix_spec {a : DepositAccounts} {amount minOut slot nav : UInt64}
    {s t : SvmState} (room : MathSpecs.StackRoom s 2400) (bound : a.n.toNat ≤ 255) (enough : 10 ≤ a.n.toNat)
    (run : depositPrefix a amount s = .ok (minOut, slot, nav) t) :
    SymExec.SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 2400 ∧ DepositCfg s t := by
  obtain ⟨lo, hi⟩ := room
  unfold depositPrefix at run
  obtain ⟨optional, u, head, run⟩ := (bind_ok_iff ..).mp run
  have pureOp : PureM (OracleAmmMatcher.ammOptIxU64 a.ix 17 9) := by
    unfold OracleAmmMatcher.ammOptIxU64
    exact SvmPeel.PureOp.pureM
  have same := pureOp s optional u head
  subst u
  unfold PercolatorVault.getClockSlot at run
  svm_symexec +split run using [deposit_count_step, deposit_nav_full_step, deposit_spot_full_step]
  all_goals try first | assumption | rfl | omega
  all_goals try (solve | simp_all only [writeU64_stackSp, SymExec.withStackSp])
  all_goals try (solve |
    rw [hloadFreshPvNav_2, show s₆.readU64 (ctx + 16) = count from by svm_pres_close]
    exact hpvDepositMktCount)
  all_goals
    refine ⟨by svm_pres_close, PeelFrameAuto.StackStep.mono hstack (by decide), ?_⟩
    have lw64 (w : SvmState) (p v : Ptr) : (w.writeU64 p v).linkedCalleeProgs = w.linkedCalleeProgs := rfl
    have startCfg : DepositCfg s s₆ := by
      simpa only [DepositCfg, hs₆, hs₅, hs₄, hs₃, hs₁, SymExec.withStackSp,
        writeU64_cpiHandler, lw64] using deposit_clock_config hclock
    exact ⟨hpvCheckDepositSpotAligned_1.1.trans (hloadFreshPvNav_1.1.trans startCfg.1),
      hpvCheckDepositSpotAligned_1.2.trans (hloadFreshPvNav_1.2.trans startCfg.2)⟩
private theorem scf_init (a : DepositAccounts) (magic : UInt32) : SwapCpiFree (depositInit a magic) := by
  unfold depositInit
  refine SwapCpiFree.ite _ (fun _ => ?_) (fun _ => ?_)
  · exact SwapCpiFree.bind (SwapCpiFree.isSigner _) fun _ => SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.zeroWords _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU32 _ _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.pubkeyCopy _ _) fun _ => SwapCpiFree.pubkeyCopy _ _
  · exact SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.pubkeyEq _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.pubkeyEq _ _) fun _ =>
      SwapCpiFree.require _ _
theorem deposit_init_old {a : DepositAccounts} {s t : SvmState}
    (run : depositInit a (s.readU32 (a.receipt.dataPtr + PvRecOff.magic)) s = .ok () t) :
    s.readU32 (a.receipt.dataPtr + PvRecOff.magic) = 0 ∨ (s.readU32 (a.receipt.dataPtr + PvRecOff.magic) = MAGIC_PVREC ∧
        readPubkey s (a.receipt.dataPtr + PvRecOff.vault) = accKey s a.vault) := by
  unfold depositInit at run
  split at run
  · rename_i fresh
    exact Or.inl (by simpa only [beq_iff_eq] using fresh)
  · svm_symexec run
    exact Or.inr ⟨hreq, hreq_1⟩
private theorem scf_pricing (data : Ptr) (amount total nav : UInt64) :
    SwapCpiFree (depositPricing data amount total nav) := by
  unfold depositPricing
  refine SwapCpiFree.ite _ (fun _ => ?_) (fun _ => ?_)
  · exact SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.checkedAdd64 _ _) fun _ => SwapCpiFree.pure _
  · exact SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.mulDiv64 _ _ _) fun _ =>
      SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.checkedAdd64 _ _) fun _ =>
      SwapCpiFree.pure _
theorem deposit_table_spec {a : DepositAccounts} {accs : Ptr} {s t : SvmState} (room : MathSpecs.StackRoom s 56)
    (run : depositTable a s = .ok accs t) :
    SymExec.SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 56 ∧ DepositCfg s t ∧
      (t.readU64 (accs + 0) = a.dex ∧ t.readU64 (accs + 8) = a.vaultPfl ∧
        t.readU64 (accs + 16) = a.depositor ∧ t.readU64 (accs + 24) = a.depositorTok ∧
        t.readU64 (accs + 32) = a.mint ∧ t.readU64 (accs + 40) = a.dexVault ∧
        t.readU64 (accs + 48) = a.tokProg) := by
  obtain ⟨lo, hi⟩ := room
  unfold depositTable at run
  svm_symexec run
  subst accs
  refine ⟨by svm_pres_close, hstack, ⟨?_, ?_⟩, by svm_pres_close, by svm_pres_close, by svm_pres_close,
    by svm_pres_close, by svm_pres_close, by svm_pres_close, by svm_pres_close⟩
  · rw [hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
    rfl
  · rw [hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
    rfl
structure DepositFields (a : DepositAccounts) (s t : SvmState) (minted total : UInt64) : Prop where
  frame : MemStackOr s t (fun x => inSpan a.vault.dataPtr PvOff.size x ∨
    inSpan a.receipt.dataPtr PvRecOff.size x)
  shares : (t.readU64 (a.receipt.dataPtr + PvRecOff.shares)).toNat =
    (if s.readU32 (a.receipt.dataPtr + PvRecOff.magic) == 0 then 0
      else (s.readU64 (a.receipt.dataPtr + PvRecOff.shares)).toNat) + minted.toNat
  pending : t.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
    (if s.readU32 (a.receipt.dataPtr + PvRecOff.magic) == 0 then 0
      else s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares))
  totalRead : t.readU64 (a.vault.dataPtr + PvOff.totalShares) = total
  pendingTotal : t.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) =
    s.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)
  magic : t.readU32 (a.receipt.dataPtr + PvRecOff.magic) = MAGIC_PVREC
  binding : readPubkey t (a.receipt.dataPtr + PvRecOff.vault) = accKey s a.vault
  vaultMagic : t.readU32 (a.vault.dataPtr + PvOff.magic) = s.readU32 (a.vault.dataPtr + PvOff.magic)
theorem deposit_pre_fields {a : DepositAccounts} {s initialized preState priced written staged : SvmState}
    {amount minOut slot nav minted total accs : UInt64} (layout : DepositLayout a) (room : MathSpecs.StackRoom s 4000)
    (bound : a.n.toNat ≤ 255) (enough : 10 ≤ a.n.toNat)
    (init : depositInit a (s.readU32 (a.receipt.dataPtr + PvRecOff.magic)) s = .ok () initialized)
    (pre : depositPrefix a amount initialized = .ok (minOut, slot, nav) preState)
    (price : depositPricing a.vault.dataPtr amount (preState.readU64 (a.vault.dataPtr + PvOff.totalShares))
      nav preState = .ok (minted, total) priced) (write : pvApplyDepositReceipt a.receipt.dataPtr a.vault.dataPtr
      (s.readU32 (a.receipt.dataPtr + PvRecOff.magic) != 0) slot amount minted total priced = .ok () written)
    (table : depositTable a written = .ok accs staged) :
    DepositFields a s staged minted total ∧ MathSpecs.StackStep s staged 2464 ∧ DepositCfg s staged ∧
      MathSpecs.StackRoom written 56 ∧ ((s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat = 0 ∧
        DEAD_PV_SHARES.toNat < amount.toNat ∧ minted.toNat = amount.toNat - DEAD_PV_SHARES.toNat ∧
        total.toNat = nav.toNat + amount.toNat ∨ 0 < (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat ∧
        total.toNat = (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat + minted.toNat) := by
  have initSpec := deposit_initialize_frame layout.poolSpan layout.receiptSpan layout.separate layout.poolKey
    layout.ownerKey layout.poolKeySeparate layout.ownerKeySeparate init
  have initSp := initSpec.2.1
  have initHi : initialized.stackSp.toNat ≤ STACK_MEM_HI.toNat := initSp ▸ room.2
  have preSpec := deposit_prefix_spec ⟨initSp ▸ Nat.le_trans (by decide) room.1, initHi⟩ bound enough pre
  have priceRoom : MathSpecs.StackRoom preState 8 :=
    ⟨by
        have := preSpec.2.1.1
        have := room.1
        rw [initSp] at *
        omega, Nat.le_trans preSpec.2.1.2 initHi⟩
  have priceSpec := deposit_pricing_spec priceRoom price
  have before := preSpec.1.trans_same priceSpec.2.1
  have clean {p n : Ptr} (span : SpanValid p n) : AccMemUnchanged initialized priced p n :=
    before.accMemUnchanged (Nat.le_trans initHi span.1) (fun _ _ hit => hit)
  obtain ⟨applySpec, vMagicEq, applySp, applyCpi, applyLinked⟩ :=
    deposit_apply_all layout.receiptSpan layout.poolSpan (spansDisjoint_symm layout.separate) write
  have writtenRoom : MathSpecs.StackRoom written 56 := by
    have := preSpec.2.1.1
    have := priceSpec.1.1
    have := room.1
    rw [initSp] at *
    rw [MathSpecs.StackRoom, applySp]
    exact ⟨by omega, Nat.le_trans priceSpec.1.2 priceRoom.2⟩
  have tab := deposit_table_spec writtenRoom table
  have stagedClean {p n : Ptr} (span : SpanValid p n) : AccMemUnchanged written staged p n :=
    tab.1.accMemUnchanged (Nat.le_trans writtenRoom.2 span.1) (fun _ _ hit => hit)
  have poolClean := initSpec.1.accMemUnchanged layout.poolSpan
    (fun _ hit => not_inSpan_of_spansDisjoint (spansDisjoint_symm layout.separate) hit)
  have preClean : AccMemUnchanged initialized preState a.vault.dataPtr PvOff.size :=
    preSpec.1.accMemUnchanged (Nat.le_trans initHi layout.poolSpan.1) (fun _ _ hit => hit)
  have equation := priceSpec.2.2.2
  rw [← preClean.readU64 layout.poolSpan (off := PvOff.totalShares) (by decide),
    ← poolClean.readU64 layout.poolSpan (off := PvOff.totalShares) (by decide)] at equation
  have c0 := (scf_init a _).preserves_cfg init
  have c2 := (scf_pricing a.vault.dataPtr amount _ nav).preserves_cfg price
  have rc64 (off : Ptr) (fit : off.toNat + 8 ≤ PvRecOff.size.toNat) :=
    ((stagedClean layout.receiptSpan).readU64 layout.receiptSpan (off := off) fit).symm
  have cl64 (off : Ptr) (fit : off.toNat + 8 ≤ PvRecOff.size.toNat) :=
    (clean layout.receiptSpan).readU64 layout.receiptSpan (off := off) fit
  have sp64 (off : Ptr) (fit : off.toNat + 8 ≤ PvOff.size.toNat) :=
    ((stagedClean layout.poolSpan).readU64 layout.poolSpan (off := off) fit).symm
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, writtenRoom, equation.imp id (fun later => ⟨later.1, later.2.2.2⟩)⟩
  · have first : MemStackOr s priced (fun x => inSpan a.vault.dataPtr PvOff.size x ∨
        inSpan a.receipt.dataPtr PvRecOff.size x) :=
      (initSpec.1.weaken (fun _ => Or.inr)).then_stack (before.to_memStackOr initHi)
    exact (first.trans_same (applySpec.1.weaken (fun _ hit => hit.symm))).then_stack
      (tab.1.to_memStackOr writtenRoom.2)
  · rw [rc64 PvRecOff.shares (by decide), applySpec.2.1, ← cl64 PvRecOff.shares (by decide), initSpec.2.2.1]
    simp only [apply_ite, UInt64.toNat_zero]
  · rw [rc64 PvRecOff.pendingWithdrawShares (by decide), applySpec.2.2.2.1,
      ← cl64 PvRecOff.pendingWithdrawShares (by decide), initSpec.2.2.2.1]
  · exact (sp64 PvOff.totalShares (by decide)).trans applySpec.2.2.1
  · rw [sp64 PvOff.totalPendingShares (by decide), applySpec.2.2.2.2.1,
      ← (clean layout.poolSpan).readU64 layout.poolSpan (off := PvOff.totalPendingShares) (by decide),
      ← poolClean.readU64 layout.poolSpan (off := PvOff.totalPendingShares) (by decide)]
  · rw [← (stagedClean layout.receiptSpan).readU32 layout.receiptSpan (off := PvRecOff.magic) (by decide),
      applySpec.2.2.2.2.2.1,
      ← (clean layout.receiptSpan).readU32 layout.receiptSpan (off := PvRecOff.magic) (by decide),
      initSpec.2.2.2.2.1]
  · rw [← (stagedClean layout.receiptSpan).readPubkey layout.receiptSpan (off := PvRecOff.vault) (by decide),
      applySpec.2.2.2.2.2.2,
      ← (clean layout.receiptSpan).readPubkey layout.receiptSpan (off := PvRecOff.vault) (by decide),
      initSpec.2.2.2.2.2.1]
  · rw [← (stagedClean layout.poolSpan).readU32 layout.poolSpan (off := PvOff.magic) (by decide), vMagicEq,
      ← (clean layout.poolSpan).readU32 layout.poolSpan (off := PvOff.magic) (by decide),
      ← poolClean.readU32 layout.poolSpan (off := PvOff.magic) (by decide)]
  · have s1 : MathSpecs.StackStep s preState 2400 := by simpa only [MathSpecs.StackStep, initSp] using preSpec.2.1
    have s2 : MathSpecs.StackStep s priced 2408 := MathSpecs.StackStep.trans (k1 := 2400) (k2 := 8) s1 priceSpec.1
    have s3 : MathSpecs.StackStep s written 2408 := by simpa only [MathSpecs.StackStep, applySp] using s2
    exact MathSpecs.StackStep.trans (k1 := 2408) (k2 := 56) s3 tab.2.1
  · exact ⟨tab.2.2.1.1.trans (applyCpi.trans (c2.1.trans (preSpec.2.2.1.trans c0.1))),
      tab.2.2.1.2.trans (applyLinked.trans (c2.2.trans (preSpec.2.2.2.trans c0.2)))⟩
/-- Bootstrap history records the NAV returned by the actual serialized deposit prefix. -/
def VaultDepositDeadWitness (progId vault : Pubkey) (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (hCpi : VerifyCpiHandler) (dead dead' : Nat) : Prop :=
  dead' = dead ∨ ∃ (a : DepositAccounts) (initialized preState : SvmState) (minOut slot nav : UInt64),
    let initial := serializeTxWithCpi c metas signers ix progId hCpi
    DepositAdmission a ACC_MEM_LO initial ∧
    depositInit a (initial.readU32 (a.receipt.dataPtr + PvRecOff.magic)) initial = .ok () initialized ∧
    depositPrefix a (initial.readU64 (a.ix.ptr + 1)) initialized = .ok (minOut, slot, nav) preState ∧
    accKey initial a.vault = vault ∧ vaultTotalShares c vault = 0 ∧ dead' = nav.toNat + DEAD_PV_SHARES.toNat
/-- The compiled successful handler commits the exact receipt and vault share equations. -/
structure DepositBundleFacts {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (a : DepositAccounts) : Prop where
  slots : DepositSlots b a
  poolOwner : (b.acct 0).owner = progId
  recOwner : (b.acct 1).owner = progId
  poolSize : (b.acct 0).data.size = PvOff.size.toNat
  recSize : (b.acct 1).data.size = PvRecOff.size.toNat
  countBound : a.n.toNat ≤ 255
  wp : TxCommitFrame.WritableSlot b 0
  wr : TxCommitFrame.WritableSlot b 1
theorem deposit_serial_header {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (i : Fin n) {initial : SvmState}
    (nd : b.nonDup i = true) (mem : initial.mem = b.sPre.mem) :
    accKey initial (b.slotPtr i.val) = b.key i ∧ accOwner initial (b.slotPtr i.val) = (b.acct i).owner ∧
      initial.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct i).data.size := by
  have facts := b.slot_hdr_info_of_unchanged nd (fun x _ => congrFun mem.symm x)
  exact ⟨facts.1, facts.2.1, facts.2.2.1⟩
theorem deposit_size_nat {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (i : Fin n) (nd : b.nonDup i = true) :
    (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size := by
  apply UInt64.toNat_ofNat_of_lt'
  change (b.acct i).data.size < 2 ^ 64
  have bound := (b.slot_info nd).2.1
  omega
end Percolator.Verify.AbstractShareLedgerVaultDeposit
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultDeposit."
