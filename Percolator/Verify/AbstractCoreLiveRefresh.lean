import Percolator.Verify.AbstractCoreLiveFields

namespace Percolator.Verify.AbstractCoreLiveRefresh

open AbstractCoreLiveInsBuf AbstractCoreLiveFields LeanSVM LeanSVM.Verify TypedChainComposition AbstractInsuranceSpecs
open TypedInsCoreLiveOpsLaw AbstractBufferNavAndBounty LeanSVM.Verify.SvmPeel
  LeanSVM.Verify.PeelFrameAuto AbstractVaultSpecs
open LeanSVM.Verify.FrameAuto LeanSVM.Verify.AgaveAuto AbstractSimpleSpecs AbstractCoreInsBufLink AbstractTradeWire1
open Percolator.Core.Kernels.Specs

theorem refresh_require_market (base other err : Ptr) : PureOp (Leg.require_market base other err) :=
  ⟨PureM.requireKeyEq _ _ _⟩

attribute [local instance] refresh_require_market

section
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
  (hRun : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO
    (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () sPost)
include hB hRun

private theorem refreshLeg_both :
    ∃ u : DMPCtx c metas signers ix pid,
      c.accts (u.b.key 1) = some u.oM ∧
      TxCert (u.b.sPreCpi hCpi) sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) ∧
      ∀ {m1 m2 : ChainAcct},
        mktOf m1 = Market.read u.b.sPre (u.b.dataPtr 1) →
        mktOf m2 = Market.read sPost (u.b.dataPtr 1) →
        InsSettleShape m1 m2 ∧ BufChargeShape m1 m2 := by
  obtain ⟨⟨dex, mkt, pfl, slice, prog⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi hB hParse hChk hR1 hR2
  have pf := u.pf
  svm_peel_step h
  obtain ⟨slot, sC, hClk, h⟩ := (bind_ok_iff ..).mp h
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix pid hCpi
    (k := 96) (by omega)
  have clock := o13_clock (room.mono (by omega)) hClk
  have hSp : StackRoom sC 56 := StackStep.room_after (need := 56) (k := 40) room clock.2
  have clockM : Market.read sC (u.b.dataPtr 1) = Market.read u.b.sPre (u.b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm clock.1 (fun _ _ h => h.elim)
  svm_peel_all h
  obtain ⟨slotIdx, sF, hFind, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hs, hFR⟩ := findLegLoop_spec (h := hFind)
  subst sF
  svm_peel_step h
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  svm_peel_step h
  refine ⟨u, u.hM, ?_⟩
  rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
  all_goals
    svm_peel_step h
    rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
    · svm_peel_step h
      rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
      all_goals
        svm_peel_step h
        obtain ⟨_, _, hk, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨-, hstep⟩ := mulDiv64CeilSat_spec (by decide) (hSp.mono (by omega)) hk
        svm_peel_all h
        have f := pf.leg hi
        have c1 := (Ctx.init : Ctx sC sC _ _ _ _ _ _ _ _).stackOnly f hstep.2.1
        obtain ⟨r1, w1⟩ := Leg.read_after_set_bankruptMark _ _ _ _ f.vl
          ((storeU8_ok_iff _ _ _ _ _ _).mpr rfl)
        have c2 := c1.wL f (by decide) (by decide) (c1.rl ▸ r1) w1
        obtain ⟨r2, w2⟩ := Leg.read_after_set_lastRefreshSlot _ _ _ _ f.vl h
        have c3 := c2.wL f (by decide) (by decide) (c2.rl ▸ r2) w2
        refine ⟨txcert_stack pf clock.1 (txcert_of_ctx pf hi c3 (Mild.refl _ _ _) ⟨rfl, rfl⟩
          (o10_txcert_refl sPost _ _ _)), fun {m1 m2} hm1 hm2 => ?_⟩
        obtain ⟨cash, front, buffer, status, bps⟩ := insBufFieldsEq_of_market_eq
          (hm2.trans (c3.rm.trans (hm1.trans clockM.symm).symm))
        exact ⟨insSettleShape_keep status (congrArg UInt64.toNat cash) (congrArg UInt64.toNat front) bps,
          bufChargeShape_of_eq (congrArg UInt64.toNat buffer) status bps⟩
    · svm_peel_step h
      obtain ⟨rr, settled, settle, free⟩ := (bind_ok_iff ..).mp h
      refine ⟨txcert_stack pf clock.1 ((o13_settle_cert pf hi hSp (o10_first hFR hi) settle).1.trans
        (o13_free_cert pf hi free)), fun {m1 m2} hm1 hm2 => ?_⟩
      have after := (AbstractTradeWire3.freeLegIfEmpty_pres pf hi free).2.1
      exact (compiled_settleAndRefreshLeg_insBufShape (pid := pid) (sg := signers) pf hi slot false rfl rfl rfl rfl
        hSp settle (hm1.trans clockM.symm) (hm2.trans after)).imp_right And.left

/-- Both compiled refresh branches: the probe frames market bytes and settlement supplies the shapes. -/
theorem refreshLeg_shapes :
    ∃ u : DMPCtx c metas signers ix pid,
      c.accts (u.b.key 1) = some u.oM ∧ ∀ {m1 m2 : ChainAcct},
      mktOf m1 = Market.read u.b.sPre (u.b.dataPtr 1) →
      mktOf m2 = Market.read sPost (u.b.dataPtr 1) →
      InsSettleShape m1 m2 ∧ BufChargeShape m1 m2 :=
  let ⟨u, hM, _, hSh⟩ := refreshLeg_both hB hRun
  ⟨u, hM, hSh⟩

theorem refreshLeg_cert :
    ∃ u : DMPCtx c metas signers ix pid,
      TxCert (u.b.sPreCpi hCpi) sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) :=
  let ⟨u, _, hCert, _⟩ := refreshLeg_both hB hRun
  ⟨u, hCert⟩

end

variable {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {hCpi : VerifyCpiHandler} {post : SvmState} {key : Pubkey} {m1 m2 : ChainAcct}

/-- Closing an account preserves the financial fields of markets that remain live. -/
theorem compiled_closeAccount_ins_buf_fields
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.SimpleOps.handleCloseAccount ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m2) : InsBufFieldsEq m1 m2 := by
  obtain ⟨t, defaultRun, committed⟩ :=
    TypedSimpleWire.simple_default_run (o := .closeAccount) (by simp) run
  obtain ⟨b, -, ne, -, hWrt, wj, hOwnPre, closeSize, size, hSzVal, -, hRun⟩ :=
    AbstractSimpleSpecs.closeAccount_effect bounds defaultRun
  have ni := b.acc_nonDup
  have nj := b.dest_canon_nonDup
  have hs : (b.tx.acct 0).data.size = closeSize.toNat := by
    have info := readAccDataLen_of_dataFrame (b := b.tx) (i := 0) (dirty := []) (MemStackOr.refl _ _) ni
    exact info.symm.trans (congrArg UInt64.toNat hSzVal)
  have h4 : 4 ≤ (b.tx.acct 0).data.size := hs ▸ size.elim (· ▸ by decide) (· ▸ by decide)
  have hold : c.accts b.accKey = some (b.tx.acct 0) := present_of_data_size_pos (Nat.lt_of_lt_of_le (by decide) h4)
  have distinct : (0 : Fin 3) ≠ b.destCanon := fun eq => ne ((congrArg b.tx.key eq).trans b.dest_canon_key)
  obtain ⟨_, mid, hFr0, hLam, magic⟩ := closeTail b.tx ni nj distinct hWrt wj hSzVal
    (Nat.le_of_eq hs.symm) (hs ▸ h4) b.dest_canon_key hRun
  have slot := b.tx.slot_info ni
  have keep {x} (hx : inSlotHeaderOrData (b.tx.slotPtr 0) (b.tx.acct 0).data.size x) : t.mem x = mid.mem x := by
    have lo := inSlotHeaderOrData_ge_accLo slot.1 slot.2.1 hx
    have sep {j : Fin 3} (hj : b.tx.nonDup j = true) := TypedSimpleWire.lamports_avoid b.tx hj (D := fun _ => False)
      (0 : Fin 3).val (Nat.lt_of_lt_of_le (0 : Fin 3).isLt b.tx.hLen) (b.tx.hNonDup 0 ni) id x hx
    exact hLam x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) lo), not_or.mpr ⟨sep nj, sep ni⟩⟩)
  have head := b.tx.hdr_unchanged_of_inDirtyDataSlots hFr0 ni
  have valid := slot_spanValid (slot_base_span (b := b.tx) (i := 0) (w := 88)
    (by simp [slotSize, ABI.maxPermittedDataIncrease])) ni
  have hm := (readU32_eq_of_memEqRange (a := b.tx.dataPtr 0) (s1 := t) (s2 := mid)
    (Nat.le_trans (Nat.add_le_add_left (hs ▸ h4) _) (Nat.le_of_lt (b.tx.slot_dataSpanValid_of_eq ni hSzVal).2))
    (fun x hx => keep (.inr (.inr ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left h4 _)⟩)))).trans magic
  obtain ⟨aPost, haPost, hPostOwn, hPostSz, -, -, -, hPostU32, -⟩ := b.tx.commitTx_dirty_readback _
    (i := 0) ni hold hWrt (fun x hx => (keep (.inl hx)).trans ((head.subspan valid (off := 40) (subSz := 32)
      (by decide) x hx).symm)) fun x hx => (keep (.inr (.inl hx))).trans
        ((head.subspan valid (off := 80) (subSz := 8) (by decide) x hx).symm)
  have hRet : IsRetiredAcct pid aPost := ⟨hPostOwn.trans hOwnPre, hPostSz ▸ h4, by
    rw [hPostU32 0 h4, show (UInt64.ofNat 0 : UInt64) = 0 from rfl, u64_add_0]
    exact hm⟩
  have different : key ≠ b.accKey := fun same =>
    (by decide : MAGIC_MARKET ≠ MAGIC_CLOSED)
      (live.2.2.symm.trans (Option.some.inj ((committed ▸ haPost).symm.trans (same ▸ new)) ▸ hRet.2.2))
  have avoid := (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (dirty := (· = b.accKey)) (slots := [0]) fun _ h =>
      congrArg b.tx.key (Fin.ext (List.mem_singleton.mp h))).union
    ((TypedSimpleWire.lamports_avoid b.tx nj).union (TypedSimpleWire.lamports_avoid b.tx ni))
  obtain ⟨a, lookup, -, data, -⟩ := (accountFrame_of_avoid bounds rfl (hFr0.trans_union hLam) avoid).present
    key m1 different old
  exact insBufFieldsEq_of_lookup_data new (committed ▸ lookup) data

/-- Reward claims change only reward fields of their market and frame other live markets. -/
theorem compiled_claimReward_ins_buf_fields
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleClaimReward ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1) : InsBufFieldsEq m1 m2 := by
  obtain ⟨b, -, -, -, -, -, -, -, -, pre, result, -⟩ :=
    handleClaimReward_complete bounds policy hNe22 run
  by_cases tracked : key = b.key 1
  · obtain ⟨a, lookup, -, -, read⟩ := result.stateCommit
    obtain rfl : b.acct 1 = m1 := acctOrEmpty_eq_of_lookup (tracked ▸ old)
    obtain rfl : a = m2 := Option.some.inj (lookup.symm.trans (tracked ▸ new))
    exact ⟨congrArg Market.insurance read, congrArg Market.insFronted read,
      congrArg Market.buffer read, congrArg Market.status read, congrArg Market.maxFrontBps read⟩
  · exact vault_transfer_other_fields result hNe22 old new live
      (key_ne_of_size b old pre.dexSize live (by decide)) tracked

section
variable (op : LiveOp)
  (scope : op ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio,
    .depositCollateral, .withdrawCollateral, .claimReward, .closeAccount, .setPortfolioMatcher])
include scope

/-- The two frame records are consequences of equality of the five financial fields. -/
theorem frame_records (fields : InsBufFieldsEq m1 m2) :
    CoreLiveOpRecord op sg m1 m2 ∧ CoreBufLiveOpRecord op sg m1 m2 := by
  obtain ⟨cash, front, buffer, status, bps⟩ := fields
  have frontN := congrArg UInt64.toNat front
  cases op
  all_goals first
    | contradiction
    | exact ⟨⟨status, frontN, Nat.le_of_eq (congrArg _ cash.symm), bps⟩, ⟨status, congrArg _ buffer, frontN, bps⟩⟩

variable (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
  (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi)
  (hNe22 : pid ≠ splToken2022ProgId)
  (run : op.handler ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
  (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
  (live1 : isLiveMktAcct pid m1) (live2 : isLiveMktAcct pid m2)
include bounds policy h22 hNe22 run old new live1 live2

/-- All nine compiled financial frame operations preserve the five tracked fields. -/
theorem compiled_frame_liveOps_ins_buf_fields : InsBufFieldsEq m1 m2 := by
  cases op
  all_goals first
    | contradiction
    | exact compiled_initDex_ins_buf_fields bounds policy hNe22 h22 run old new live1
    | exact compiled_createMarket_ins_buf_fields bounds run old new live1
    | exact compiled_updateOracle_ins_buf_fields bounds run old new
    | exact compiled_initPortfolio_ins_buf_fields bounds run old new live1
    | exact compiled_depositCollateral_ins_buf_fields bounds policy hNe22 run old new live1
    | exact compiled_withdrawCollateral_ins_buf_fields bounds policy hNe22 run old new live1
    | exact compiled_claimReward_ins_buf_fields bounds policy hNe22 run old new live1
    | exact compiled_closeAccount_ins_buf_fields bounds run old new live2
    | exact compiled_setPortfolioMatcher_ins_buf_fields bounds run old new live1

/-- Compiled frame operations discharge both laws and preserve resolved fronting. -/
theorem compiled_frame_liveOps_discharge_ins_buf_laws (zero : ResolvedFrontedZero m1) :
    MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧ ResolvedFrontedZero m2 :=
  ins_buf_laws_of_fields_eq
    (compiled_frame_liveOps_ins_buf_fields op scope bounds policy h22 hNe22 run old new live1 live2) zero

end

theorem dmp_commit_read (u : DMPCtx c metas sg ix pid)
    (cert : TxCert (u.b.sPreCpi hCpi) post (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)) :
    ∃ m2, (commitTx c metas sg post).accts (u.b.key 1) = some m2 ∧
      mktOf m2 = Market.read post (u.b.dataPtr 1) := by
  have frame : MemStackOr u.b.sPre post (u.b.inDirtyDataSlots [0, 1, 2]) :=
    cert.1.weaken fun _ hx => dmp_foot_dirty u hx
  obtain ⟨m2, hm2, -, -, -, read⟩ := Market.readBytes_commitTx u.b rfl frame
    (u.hnd 1) u.hM (u.szM ▸ Nat.le_refl _) u.wM
  exact ⟨m2, hm2, read⟩

theorem settle_laws_of_shapes {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (ins : InsSettleShape m1 m2) (buf : BufChargeShape m1 m2) :
    InsSettleShape m1 m2 ∧ (InsSettleShape m1 m2 ∧ BufChargeShape m1 m2) ∧
      MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧
      (ResolvedFrontedZero m1 → ResolvedFrontedZero m2) :=
  ⟨ins, ⟨ins, buf⟩, mktInsStepLaw_of_insSettleShape ins,
    mktBufStepLaw_of_settleChargeRecord ins buf, resolvedFrontedZero_of_settleShape ins⟩

/-- Compiled refresh derives both financial records and the resolved-fronting preservation law. -/
theorem compiled_refreshLeg_ins_buf_laws
    (bounds : AgaveTxBounds c metas sg ix)
    (run : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      CoreLiveOpRecord .refreshLeg sg m1 m2 ∧ CoreBufLiveOpRecord .refreshLeg sg m1 m2 ∧
      MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧
      (ResolvedFrontedZero m1 → ResolvedFrontedZero m2) := by
  obtain ⟨u, _, cert, shapes⟩ := refreshLeg_both bounds run
  obtain ⟨m2, hm2, read⟩ := dmp_commit_read u cert
  obtain ⟨ins, buf⟩ := shapes u.rdM read
  exact ⟨u.b.key 1, u.oM, m2, u.hM, hm2, settle_laws_of_shapes ins buf⟩

end Percolator.Verify.AbstractCoreLiveRefresh
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreLiveRefresh."
