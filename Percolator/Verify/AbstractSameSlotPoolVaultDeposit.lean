import Percolator.Verify.AbstractSameSlotPoolVaultDepBook

/-!
Pre-CPI rights monotonicity and same-slot timing/rights preservation for
`PercolatorVault` Op 2 (`DepositVault`).
-/

namespace Percolator.Verify.AbstractSameSlotPoolVaultDeposit

open LeanSVM LeanSVM.Verify LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace AbstractShareLedgerOps AbstractShareLedgerVault
open AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultDeposit AbstractShareLedgerVaultTakeover
open AbstractShareLedgerVaultTakeoverCommit
open Percolator.Verify.AbstractSameSlotPoolTypes AbstractSameSlotPoolTrace AbstractSameSlotPoolVaultPres
open Percolator.Verify.AbstractSameSlotPoolVaultDepCfg AbstractSameSlotPoolVaultDepHelper
open Percolator.Verify.AbstractSameSlotPoolVaultDepBundle AbstractSameSlotPoolVaultDepBook

theorem dep_staged_rights {p : Pool} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : DepositAccounts} {accs : Ptr} {staged : SvmState}
    {b : TxSlotBundle c metas signers ix p.program 10}
    (hk : p.kind = .vault) (prot : (timing p c).protectedPool)
    (st : DepStaged p c metas signers ix hCpi a accs staged b) :
    ∀ r, rights p (commitTx c metas signers staged) r ≤ rights p c r := by
  let mid := commitTx c metas signers staged
  have hdirty := dep_frame_dirty st.pre.nd st.pre.poolSize st.pre.recSize st.frame
  intro r
  by_cases hr0 : r = b.key 0
  · subst hr0
    have rb0 := (TxCommitFrame.readback_of_header st.pre.wrPool
      (b.hdr_unchanged_of_inDirtyDataSlots hdirty (st.pre.nd 0))).1
    have hsz : (mid.acctOrEmpty (b.key 0)).data.size = PvOff.size.toNat := by
      rw [rb0.data_eq, readByteArray_size, st.pre.poolSize]
    have hnl : liveReceiptB vaultReceiptLayout p.program p.key mid (b.key 0) = false := by
      cases hl : liveReceiptB vaultReceiptLayout p.program p.key mid (b.key 0)
      · rfl
      · obtain ⟨_, ha, _, hs, _⟩ := liveReceiptB_iff.mp hl
        rw [Chain.acctOrEmpty, ha] at hsz
        exact False.elim ((by decide : PvOff.size.toNat ≠ PvRecOff.size.toNat) (hsz.symm.trans hs))
    exact (vault_rights_zero_of_cond_false (c := mid) (r := b.key 0) hk
      (by simp only [hnl, Bool.false_and])) ▸ Nat.zero_le _
  · by_cases hr1 : r = b.key 1
    · subst hr1
      by_cases hcond : (liveReceiptB vaultReceiptLayout p.program p.key mid (b.key 1) &&
          (byteArrayReadPubkey (mid.acctOrEmpty (b.key 1)).data PvRecOff.owner.toNat == p.owner)) = true
      · have rb1 := (TxCommitFrame.readback_of_header st.pre.wrRec
          (b.hdr_unchanged_of_inDirtyDataSlots hdirty (st.pre.nd 1))).1
        have hsz1 : (b.acct 1).data.size = 152 := st.pre.recSize
        have hPost64 (off : UInt64) (fit : off.toNat + 8 ≤ 152) :=
          slot_post_readU64 b (st.pre.nd 1) rb1 (fun _ _ => rfl) off (by omega)
        have hPre64 (off : UInt64) (fit : off.toNat + 8 ≤ 152) :
            (serializeTxWithCpi c metas signers ix p.program hCpi).readU64 (b.dataPtr 1 + off) =
              byteArrayReadU64 (c.acctOrEmpty (b.key 1)).data off.toNat := slot_pre_readU64 b (st.pre.nd 1)
          (s := serializeTxWithCpi c metas signers ix p.program hCpi) rfl off (by omega)
        have hRecM : receipt p mid (b.key 1) = ⟨(staged.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat,
            (staged.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat,
            (staged.readU64 (b.dataPtr 1 + PvRecOff.lastDepositSlot)).toNat,
            (staged.readU64 (b.dataPtr 1 + PvRecOff.withdrawUnlockSlot)).toNat⟩ := by
          simp only [receipt, hk, hcond, ↓reduceIte]
          rw [hPost64 PvRecOff.shares (by decide), hPost64 PvRecOff.pendingWithdrawShares (by decide),
            hPost64 PvRecOff.lastDepositSlot (by decide), hPost64 PvRecOff.withdrawUnlockSlot (by decide), Fin.val_one]
        have hLast : (receipt p mid (b.key 1)).last = c.slot.toNat := hRecM ▸ congrArg UInt64.toNat st.recLast
        unfold rights
        rw [st.tim]
        change eligible (timing p c) c.slot.toNat (receipt p mid (b.key 1)) ≤
          eligible (timing p c) c.slot.toNat (receipt p c (b.key 1))
        by_cases hmag :
            (serializeTxWithCpi c metas signers ix p.program hCpi).readU32 (b.dataPtr 1 + PvRecOff.magic) = 0
        · have hp := st.recPend
          simp only [beq_iff_eq.mpr hmag, ↓reduceIte] at hp
          exact eligible_after_deposit_protected (timing p c) c.slot.toNat
            (receipt p c (b.key 1)) (receipt p mid (b.key 1)) prot hLast (Or.inl (hRecM ▸ congrArg UInt64.toNat hp))
        · obtain ⟨hm, hv, ho⟩ := st.recExist hmag
          have hPost32 := slot_post_readU32 b (st.pre.nd 1) rb1 (fun _ _ => rfl) PvRecOff.magic (hsz1 ▸ by decide)
          have hPre32 := slot_pre_readU32 b (st.pre.nd 1)
            (s := serializeTxWithCpi c metas signers ix p.program hCpi) rfl PvRecOff.magic (hsz1 ▸ by decide)
          have hPostPk (off : UInt64) (fit : off.toNat + 32 ≤ 152) :=
            slot_post_readPubkey b (st.pre.nd 1) rb1 (fun _ _ => rfl) off (by omega)
          have hPrePk (off : UInt64) (fit : off.toNat + 32 ≤ 152) :=
            slot_pre_readPubkey b (st.pre.nd 1) (s := serializeTxWithCpi c metas signers ix p.program hCpi)
              rfl off (by omega)
          have hCondC : (liveReceiptB vaultReceiptLayout p.program p.key c (b.key 1) &&
              (byteArrayReadPubkey (c.acctOrEmpty (b.key 1)).data PvRecOff.owner.toNat == p.owner)) = true := by
            obtain ⟨old, hold⟩ : ∃ old, c.accts (b.key 1) = some old := by
              cases hc : c.accts (b.key 1) with
              | some old => exact ⟨old, rfl⟩
              | none => exact False.elim ((by decide : 0 ≠ 152)
                  (by simpa only [TxSlotBundle.acct, Chain.acctOrEmpty, hc, ByteArray.size_empty] using hsz1))
            have holdE := AgaveAuto.acctOrEmpty_eq_of_lookup hold
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨am, hmAc, _, _, hmagM, hvM⟩ := liveReceiptB_iff.mp hcond.1
            have hdm := congrArg (fun x => x.data) (AgaveAuto.acctOrEmpty_eq_of_lookup hmAc)
            refine Bool.and_eq_true_iff.mpr ⟨liveReceiptB_iff.mpr ⟨old, hold,
              holdE ▸ (st.pre.recOwned : (c.acctOrEmpty (b.key 1)).owner = p.program),
              holdE ▸ (st.pre.recSize : (c.acctOrEmpty (b.key 1)).data.size = PvRecOff.size.toNat),
              holdE ▸ hPre32.symm.trans (by rw [Fin.val_one, ← hm, ← Fin.val_one (n := 10)]
                                            exact hPost32.symm.trans (hdm ▸ hmagM)),
              holdE ▸ (hPrePk PvRecOff.vault (by decide)).symm.trans (by
                rw [Fin.val_one, ← hv, ← Fin.val_one (n := 10)]
                exact (hPostPk PvRecOff.vault (by decide)).symm.trans (hdm ▸ hvM))⟩,
              beq_iff_eq.mpr ((hPrePk PvRecOff.owner (by decide)).symm.trans (by
                rw [Fin.val_one, ← ho, ← Fin.val_one (n := 10)]
                exact (hPostPk PvRecOff.owner (by decide)).symm.trans hcond.2))⟩
          have hRecC : receipt p c (b.key 1) =
              ⟨(byteArrayReadU64 (c.acctOrEmpty (b.key 1)).data PvRecOff.shares.toNat).toNat,
               (byteArrayReadU64 (c.acctOrEmpty (b.key 1)).data PvRecOff.pendingWithdrawShares.toNat).toNat,
               (byteArrayReadU64 (c.acctOrEmpty (b.key 1)).data PvRecOff.lastDepositSlot.toNat).toNat,
               (byteArrayReadU64 (c.acctOrEmpty (b.key 1)).data PvRecOff.withdrawUnlockSlot.toNat).toNat⟩ := by
            simp only [receipt, hk, hCondC, ↓reduceIte]
          have hp := st.recPend
          have hu := st.recUnl
          simp only [beq_false_of_ne hmag, Bool.false_eq_true, ↓reduceIte] at hp hu
          exact eligible_after_deposit_protected (timing p c) c.slot.toNat
            (receipt p c (b.key 1)) (receipt p mid (b.key 1)) prot hLast
            (Or.inr ⟨by rw [hRecM, hRecC, hp, hPre64 PvRecOff.pendingWithdrawShares (by decide)],
              by rw [hRecM, hRecC, hu, hPre64 PvRecOff.withdrawUnlockSlot (by decide)]⟩)
      · exact (vault_rights_zero_of_cond_false hk (Bool.eq_false_iff.mpr hcond)) ▸ Nat.zero_le _
    · unfold rights
      rw [st.tim, receipt_eq_of_frame st.outFrame (fun hc => hc.elim hr0 hr1)]
      exact Nat.le_refl _

private theorem dep_cpi_same_slot {p : Pool} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : DepositAccounts} {amount accs : UInt64} {staged t : SvmState}
    {b : TxSlotBundle c metas signers ix p.program 10}
    (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict p.program (txSlotLayout c metas signers ix p.program hCpi bounds) hCpi)
    (inv : PoolLedger p c) (st : DepStaged p c metas signers ix hCpi a accs staged b)
    (cpi : cpiVaultTransfer7 a.percProg accs IxOp.depositCollateral amount 0 0 0 0 0 staged = .ok () t) :
    timing p (commitTx c metas signers t) = timing p (commitTx c metas signers staged) ∧
      ∀ r, rights p (commitTx c metas signers t) r ≤ rights p (commitTx c metas signers staged) r := by
  let L := txSlotLayout c metas signers ix p.program hCpi bounds
  let idx (j : Fin 10) : OriginalSlotIndex (txAccSpecs c metas signers) :=
    ⟨⟨j.val, (txAccSpecs_length c metas signers) ▸ Nat.lt_of_lt_of_le j.isLt b.hLen⟩, b.hNonDup j (st.pre.nd j)⟩
  have hmap : ∀ v ∈ [a.dex, a.vaultPfl, a.depositor, a.depositorTok, a.mint, a.dexVault, a.tokProg],
      ∃ j : Fin 10, v = b.slotPtr j.val := fun v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact ⟨4, st.pre.edex⟩ | exact ⟨5, st.pre.epfl⟩ | exact ⟨2, st.pre.eowner⟩ |
      exact ⟨3, st.pre.etoken⟩ | exact ⟨6, st.pre.emint⟩ | exact ⟨7, st.pre.evault⟩ | exact ⟨8, st.pre.etokProg⟩
  have hmems : ∀ v ∈ [a.dex, a.vaultPfl, a.depositor, a.depositorTok, a.mint, a.dexVault, a.tokProg],
      WireAuto.CpiBufAuto.inAccMem v 88 := fun v hv =>
    (hmap v hv).elim fun j hj => hj ▸ (WireAuto.CpiBufAuto.inAccMem_slot (st.pre.nd j)).mono (by omega)
  have hnz : (1208 : UInt64) < staged.stackSp :=
    UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le (by decide) st.room.1)
  obtain ⟨u, wire, signed, scratch, wireCfg, op, _⟩ :=
    deposit_cpi_decode (st.room.mono (by decide)) hnz hmems st.table cpi
  let call := (⟨staged.stackSp - 1208, staged.stackSp - 1208 + 40, staged.stackSp - 1208 + 280,
    Percolator.Verify.AbstractVaultWithdrawCpi.vtEntries a.dex a.vaultPfl a.depositor a.depositorTok
      a.mint a.dexVault a.tokProg,
    [a.dex, a.vaultPfl, a.depositor, a.depositorTok, a.mint, a.dexVault, a.tokProg], 0, 0⟩ :
      CpiInvokeAuto.CpiBufLayout).call
  have hdirect : cpiModeOf u (call.inv u) = .direct := by
    have hlink : u.linkedCalleeProgs = [] := wireCfg.2.2.trans st.cfg.2
    simp only [cpiModeOf, hlink, List.contains_nil, Bool.false_eq_true, ite_false]
  have henvU : CpiAgaveTxStrict p.program L u.cpiHandler := wire.handler ▸ st.cfg.1 ▸ env
  have hstep : OriginalSlotCall L call u t := originalSlot_call_of_wire wire
    (fun v hv => (hmap v hv).elim fun j hj => ⟨idx j, hj⟩) signed hdirect henvU.2
  have hrej : defaultCpiHandler u.mem (call.inv u) = (1, u.mem) := vault_deposit_cpi_default_rejects wire.dataLen op
  have hdirty := dep_frame_dirty st.pre.nd st.pre.poolSize st.pre.recSize st.frame
  have hcapPre : L.Capacity b.sPre := fun i =>
    (serializeTxWithCpi_readU64 ..) ▸ txSlotLayout_capacity c metas signers ix p.program hCpi bounds i
  have hcapSt : L.Capacity staged := fun i => by
    have hfits := L.fits i
    have hmax : ABI.maxPermittedDataIncrease.toNat = 10240 := by decide
    have hdisj (j : Fin 10) (sz : UInt64) (x : Ptr) (hlo : (L.slotPtr i).toNat ≤ x.toNat)
        (hhi : x.toNat < (L.slotPtr i).toNat + 88) (hsz : sz.toNat ≤ 10240)
        (hj : inSpan (b.dataPtr j.val) sz x) : False := by
      have hdp : (b.dataPtr j.val).toNat = (L.slotPtr (idx j)).toNat + 88 := L.dataPtr_toNat (idx j)
      unfold inSpan at hj
      change (b.dataPtr j.val).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr j.val).toNat + sz.toNat at hj
      by_cases hi : i = idx j
      · subst i
        omega
      · exact L.window_disjoint (Ne.symm hi)
          ⟨by omega, by
            unfold OriginalSlotLayout.capacity
            omega⟩
          ⟨hlo, by
            unfold OriginalSlotLayout.capacity
            omega⟩
    have hlenPtr := L.lengthPtr_toNat i
    have hlen : staged.readU64 (L.lamportsPtr i + 8) = b.sPre.readU64 (L.lamportsPtr i + 8) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        change _ ≤ _ ∧ _ < _ + (8 : Nat) at hx
        apply st.frame x
        rintro (hstk | h0 | h1)
        · exact Nat.not_lt_of_ge (Nat.le_trans (L.above i) (by omega)) hstk
        · exact hdisj 0 304 x (by omega) (by omega) (by decide) h0
        · exact hdisj 1 152 x (by omega) (by omega) (by decide) h1
    exact (congrArg UInt64.toNat hlen).symm ▸ hcapPre i
  have hprep : MemStackOr staged u (fun _ => False) := fun x hx =>
    scratch.agreeAccMem st.room.2 x (Nat.le_of_not_gt (fun h => hx (Or.inl h)))
  have hcapU : L.Capacity u := originalSlot_capacity_of_stack_frame hprep hcapSt
  let mid := commitTx c metas signers staged
  have hMidPool : ∃ v, mid.accts p.key = some v ∧ v.owner = p.program := by
    by_cases hk0 : p.key = b.key 0
    · rw [hk0]
      have rb0 := (TxCommitFrame.readback_of_header st.pre.wrPool
        (b.hdr_unchanged_of_inDirtyDataSlots hdirty (st.pre.nd 0))).1
      have hlu := commitTx_writable_at_slot c metas signers staged st.pre.wrPool.2
        (Nat.lt_of_lt_of_le (by decide) b.hLen) rfl (b.hNonDup 0 (st.pre.nd 0))
      exact ⟨_, hlu, by simpa only [Chain.acctOrEmpty, hlu] using rb0.owner_eq.trans st.pre.poolOwned⟩
    · obtain ⟨_, _, hInv⟩ := vault_live_of_ledger hk inv
      obtain ⟨v0, hv0⟩ := hInv.vaultPresent
      have hk1 : p.key ≠ b.key 1 := fun eq => by
        obtain ⟨_, hvl, _, hvsz, _⟩ := hInv.vaultLive
        have hsz : (b.acct 1).data.size = PvOff.size.toNat := by
          change (c.acctOrEmpty (b.key 1)).data.size = PvOff.size.toNat
          rw [← eq, AgaveAuto.acctOrEmpty_eq_of_lookup hvl, hvsz]
        exact (by decide : PvRecOff.size.toNat ≠ PvOff.size.toNat) (st.pre.recSize.symm.trans hsz)
      obtain ⟨vm, hvm, hown, _, _⟩ := st.outFrame.present p.key v0 (fun hc => hc.elim hk0 hk1) hv0
      exact ⟨vm, hvm, hown.trans (by simpa only [Chain.acctOrEmpty, hv0] using hInv.vaultOwned)⟩
  apply vault_mid_to_post hk bounds hMidPool
  · intro i key exec ho
    have hU := takeover_stack_readback i key exec hcapSt hprep
    have hT := takeover_one_cpi_owned_readback i key exec henvU.1 hstep hcapU (hU.1.trans ho)
    exact ⟨hT.1.trans hU.1, hT.2.trans hU.2⟩
  · intro i key exec hno hyes
    exact takeover_one_cpi_assigned_zero i key exec henvU.1 hstep hcapU hrej
      (fun h => hno ((takeover_stack_readback i key exec hcapSt hprep).1.symm.trans h)) hyes

theorem vault_deposit_step {p : Pool} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict p.program (txSlotLayout c metas signers ix p.program hCpi bounds) hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 2)
    (prot : (timing p c).protectedPool) (inv : PoolLedger p c) :
    let post := executeChainTxnWithCpi c p.program PercolatorVault.dispatch metas signers ix hCpi
    timing p post = timing p c ∧ (∀ r, rights p post r ≤ rights p c r) := by
  dsimp only [executeChainTxnWithCpi]
  cases hdisp : PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix p.program hCpi) with
  | err _ _ => exact ⟨rfl, fun _ => Nat.le_refl _⟩
  | ok r t =>
      cases r
      have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix p.program hCpi bounds
      have hread := ChainLiveness.serializeTx_ix_readU8 c metas signers ix p.program bounds 0 nonempty
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at hread
      obtain ⟨a, adm, body⟩ := deposit_handler_split (vault_dispatch_deposit_run valid.parseIxOnly_valid
        (by simpa only [serializeTxWithCpi_readU8] using hread) hdisp)
      obtain ⟨_, _, _, _, staged, _, _, _, _, _, accs, init, pre, price, write, table, cpi⟩ := dep_body_split body
      obtain ⟨b, st⟩ := dep_bookkeeping_same_slot hk bounds inv adm init pre price write table
      have hCpi := dep_cpi_same_slot hk bounds env inv st cpi
      exact ⟨hCpi.1.trans st.tim, fun r => Nat.le_trans (hCpi.2 r) (dep_staged_rights hk prot st r)⟩

end Percolator.Verify.AbstractSameSlotPoolVaultDeposit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolVaultDeposit."
