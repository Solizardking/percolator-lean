import Percolator.Verify.AbstractCoreLiveMatcherPrefix

namespace Percolator.Verify.AbstractCoreLiveLiqEffects

open AbstractCoreLiveInsBuf AbstractCoreLiveRefresh AbstractCoreLiveSweep AbstractCoreLiveClaim LeanSVM LeanSVM.Verify
open TypedChainComposition AbstractInsuranceSpecs LeanSVM.Verify.AgaveAuto AbstractCoreInsBufLink AbstractTradeWire1
open Percolator.Core.Kernels.Specs Percolator.Core.Kernels AbstractTradeWire2 AbstractLiqMode1Base TypedLiqPhases
open TypedLiqId AbstractKernelInvPfl Core.TradeAndLiqOps

section
variable {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sFeeIn sFee : SvmState} {cap lock liqFee slotIdx : UInt64} {post : SvmState}
    (accounts : DMPCtx c metas signers ix w.progId)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true) (hPol : CpiPolicyAgave w.progId hCpi)
    (hi : slotIdx.toNat < 8) (room : MathSpecs.StackRoom sFeeIn 904)
    (cert : TxCert (b.sPreCpi hCpi) sFeeIn (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (capital : (PortfolioHeader.read sFeeIn (b.dataPtr 2)).capital = cap)
    (lockedMm : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm = lock)
    (hMP : TypedLiqMeta.MPq (b.sPreCpi hCpi) sFeeIn) (hLe : liqFee.toNat ≤ cap.toNat + lock.toNat)
    (hVM : checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi))
    (run : liqFeeBlock (b.dataPtr 0) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) slotIdx) cap lock liqFee
      (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (AccountView.keyPtr (b.slotPtr 0))
      sFeeIn = .ok () sFee)
include accounts pf hnd hPol hi room cert capital lockedMm hMP hLe hVM run

private theorem fee_cpi_facts :
    Market.read sFee (b.dataPtr 1) = Market.read sFeeIn (b.dataPtr 1) ∧
    (∀ j : Fin 7, j = 3 ∨ j = 5 → (b.acct j).owner = w.progId → (b.acct j).data.size = MktOff.size.toNat →
      ∀ x, (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
        inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) →
      sFee.mem x = b.sPre.mem x) := by
  have prefixFrame : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]) :=
    cert.1.weaken fun _ => pflFoot_inDirty b hnd accounts
  have preKeep {t : SvmState}
      (frame : MemStackOr b.sPre t (TxCommitFrame.dirtyData b ([0, 1, 2] : List (Fin 7))))
      (j : Fin 7) (hj : j = 3 ∨ j = 5) (x : Ptr)
      (hx : inSpanNat (b.slotPtr j.val) (88 + (b.acct j).data.size) x) : t.mem x = b.sPre.mem x :=
    mem_clean (ds0 := [0, 1, 2]) (ds1 := []) (frame.weaken fun _ => Or.inl ∘ Or.inl ∘ dirty_lift)
      (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j)) nofun
      (Or.inl (hj.elim (fun h => h ▸ by decide) fun h => h ▸ by decide)) (Nat.le_refl _) hx
  rcases liqFeeBlock_readback pf hi _ _ liqFee _ _ _ _ _ capital lockedMm hLe run with
    ⟨-, rfl⟩ | ⟨_, sD, _, _, ctxD, _, _, _, _, _, _, _, _, runtime, hspD, hCPI⟩
  · exact ⟨rfl, fun j hj _ _ x hx =>
      preKeep prefixFrame j hj x (TypedVaultWire.span_owner_or_data_sub_slot b (hnd j) hx)⟩
  · have frame : MemStackOr b.sPre sD (TxCommitFrame.dirtyData b ([0, 1, 2] : List (Fin 7))) :=
      prefixFrame.trans_same ((ctxD.w.weaken fun _ h => wall_pflFoot pf hi h).weaken
        fun _ => pflFoot_inDirty b hnd accounts)
    have hdr (i : Fin 7) := b.slot_hdr_info_of_unchanged (hnd i) (b.hdr_unchanged_of_inDirtyDataSlots frame (hnd i))
    have seed := FrameAuto.slot_subspan (b := b) (i := 0) (off := ABI.accKeyOffset) (w := 32) (hnd 0)
      (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))
    have hb := (room.of_sp_eq hspD).mono (by decide : 449 ≤ 448 + 456)
    have caller : sD.callerProgramId = pubkeyToBytes w.progId :=
      runtime.2.trans (hMP.2.trans (serializeTx_resets_runtime c metas signers ix w.progId).2.2.2.2)
    have policy : CpiPolicyAgave (bytesToPubkey sD.callerProgramId) sD.cpiHandler := by
      rwa [caller, bytesToPubkey_pubkeyToBytes, runtime.1.trans hMP.1]
    obtain ⟨tok, -, -⟩ := TypedVaultWire.checkDexVaultAndMint_tok_vault b hnd hVM
    have mktOf (mem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat)) :
        Market.read sFee (b.dataPtr 1) = Market.read sFeeIn (b.dataPtr 1) := by
      refine (Market.read_eq_of_memStackOr pf.vm mem fun _ hx => ?_).trans ctxD.rm
      have r := FrameAuto.slot_data_span (b := b) (i := 1) (hnd 1)
        (Nat.le_add_right_of_le (size_le accounts.hM accounts.szM))
      exact slot_avoid b (ds0 := []) (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 1 (hnd 1)) (by decide)
        ⟨Nat.le_trans r.1 hx.1, Nat.lt_of_lt_of_le hx.2 r.2⟩ (Or.inl nofun) ∘ Or.imp_left Or.inr
    rcases tok with tok | tok
    · let slots : TxCommitFrame.TransferSlots b :=
        ⟨6, 5, 4, 3, 5, hnd 6, hnd 5, hnd 4, hnd 3, hnd 5, by decide, tok⟩
      have ctx := TransferContext.of_bundle slots frame
      obtain ⟨transferPost, -, -, -, -⟩ := SplTransferAuto.spl_transfer_checked_signed_postgen_spec policy hb
        (SplTransferAuto.TransferGeometry.of_context ctx).1 (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1)
        (FrameAuto.slot_spanValid seed (hnd 0)).2 (fun _ => ctx.disjoint) hCPI
      obtain ⟨-, -, -, -, lenSrc, lenDst, -⟩ := transferPost.pre
      have src := (readAccDataLen_of_dataFrame frame (hnd 5)).symm.trans (congrArg UInt64.toNat lenSrc)
      have dst := (readAccDataLen_of_dataFrame frame (hnd 3)).symm.trans (congrArg UInt64.toNat lenDst)
      exact ⟨mktOf fun x hx => TxCommitFrame.transfer_slotFrame (hnd 5) (hnd 3) transferPost.frame x
          (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h)),
        fun j hj _ hsz => False.elim ((by decide : (165 : Nat) ≠ MktOff.size.toNat)
          ((hj.elim (· ▸ dst) (· ▸ src)).symm.trans hsz))⟩
    · obtain ⟨-, -, -, transferFrame, keep, -, -⟩ := AbstractToken2022VaultCpi.tokenTransferCheckedSigned_tok22_frame
        b hnd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide) (by decide) (by decide) (Or.inl rfl)
        hPol w.hProgNe2022 frame (runtime.1.trans hMP.1) caller (runtime.3.trans hMP.3) hb.1 hb.2
        (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
        ((hdr 6).1.trans tok) hCPI
      exact ⟨mktOf fun x hx => transferFrame x (Nat.le_of_not_lt fun h => hx (.inr (.inr h)))
          fun h => hx (.inr (.inl h)),
        fun j hj hown _ x hx => (keep j (((hdr j).2.1.trans hown).symm ▸ w.hProgNe2022) x hx).trans
          (preKeep frame j hj x (TypedVaultWire.span_owner_or_data_sub_slot b (hnd j) hx))⟩

theorem fee_market_eq : Market.read sFee (b.dataPtr 1) = Market.read sFeeIn (b.dataPtr 1) :=
  (fee_cpi_facts accounts pf hnd hPol hi room cert capital lockedMm hMP hLe hVM run).1

theorem fee_token_slot_keep
    (j : Fin 7) (hj : j = 3 ∨ j = 5) (a : ChainAcct) (old : c.accts (b.key j) = some a)
    (live : isLiveMktAcct w.progId a)
    (tailKeep : ∀ x, inSpanNat (b.slotPtr j.val) (88 + (b.acct j).data.size) x →
      post.mem x = sFee.mem x) :
    ∃ a', (commitTx c metas signers post).accts (b.key j) = some a' ∧ a'.data = a.data := by
  have preAccount : b.acct j = a := acctOrEmpty_eq_of_lookup old
  have keep := (fee_cpi_facts accounts pf hnd hPol hi room cert capital lockedMm hMP hLe hVM run).2
    j hj (preAccount ▸ live.1) (preAccount ▸ live.2.1)
  obtain ⟨a', lookup, -, data⟩ := (TypedVaultWire.commit_slot_unchanged_of_mem b (hnd j) fun x hx =>
    (tailKeep x (TypedVaultWire.span_owner_or_data_sub_slot b (hnd j) hx)).trans (keep x hx)).1 a old
  exact ⟨a', lookup, data⟩
end

private theorem raw_effect {d m p i raw cur : Ptr} {s t : SvmState} {side : Option UInt8}
    (pf : PFrame d m p) (hi : i.toNat < 8) (room : MathSpecs.StackRoom s 40)
    (run : rawLegOp m p i raw cur side s = .ok () t) : FinancialEffect s t d m := by
  obtain ⟨_, _, _, c, _⟩ := AbstractKernelInvPfl.rawLeg_effect pf hi room run
  apply FinancialEffect.of_fields
  rw [c.rm]
  exact MarketInsBufEq.refl _

private theorem free_effect {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (run : freeLegIfEmpty p i s = .ok () t) : FinancialEffect s t d m :=
  FinancialEffect.of_mkt_eq (AbstractTradeWire3.freeLegIfEmpty_pres pf hi run).2.1
theorem adl_step {a b r : UInt64} {s t : SvmState} (room : MathSpecs.StackRoom s 8)
    (h : deriveAdlU64 a b s = .ok r t) : MathSpecs.StackStep s t 8 ∧ MemStackOr s t (fun _ => False) :=
  ⟨(deriveAdlU64_spec room h).2.2.1, (deriveAdlU64_spec room h).2.2.2.1⟩
theorem prop_step {a b c r : UInt64} {s t : SvmState} (room : MathSpecs.StackRoom s 8)
    (h : proportionalOiForRawU64 a b c s = .ok r t) : MathSpecs.StackStep s t 8 ∧ MemStackOr s t (fun _ => False) :=
  ⟨(proportionalOiForRawU64_spec room h).2.1, (proportionalOiForRawU64_spec room h).2.2.1⟩
theorem mode0_effect {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (side : UInt8) (raw cur : UInt64) (room : MathSpecs.StackRoom s 128)
    (live : (Market.read s m).status = STATUS_ACTIVE ∨ (Market.read s m).status = STATUS_WINDDOWN)
    (h : mode0Phase m p i side raw cur s = .ok () t) : FinancialEffect s t d m := by
  obtain ⟨q, -, -⟩ := AbstractExactCoreSpecLiqClear.mode0Phase_exact pf hi side raw cur Ctx.init room h
  change SettleEffect _ _
  rw [q.rm]
  exact mode0_settle side _ _ raw live
theorem mode1_effect {dex mkt victim takeover : AccountView}
    (pf : PFrame dex.dataPtr mkt.dataPtr victim.dataPtr) {i : UInt64} (hi : i.toNat < 8)
    (tf : TakerFrameU dex.dataPtr mkt.dataPtr victim.dataPtr takeover.dataPtr mkt.keyPtr)
    {side : UInt8} {raw cur mid fresh oi : UInt64} {s t : SvmState} (room : MathSpecs.StackRoom s 456)
    (h : mode1Rest dex mkt victim takeover side raw cur mid fresh i oi s = .ok () t) :
    FinancialEffect s t dex.dataPtr mkt.dataPtr := by
  obtain ⟨j, s4, find, h⟩ := (bind_ok_iff ..).mp (SvmPeel.bind_require_ok h).2
  obtain ⟨hj, _, dx4, mk4, _⟩ :=
    findOrAllocLegSlot_preserves_lockedMm tf.pf tf.keyDisj tf.keyNW s s4 find
  obtain ⟨_, active, _, _, _, _, sp4, _⟩ := AbstractTradeWire3.findOrAllocLegSlot_pres tf.pf _ _ find
  have room4 := room.of_sp_eq sp4
  obtain ⟨_, s6, settle, h⟩ := (bind_ok_iff ..).mp (SvmPeel.bind_require_ok (SvmPeel.bind_loadU8_ok h)).2
  have b6 := (show FinancialEffect s4 s6 dex.dataPtr mkt.dataPtr from
    settle_effect tf.pf hj cur false rfl rfl rfl rfl (room4.mono (by omega)) settle)
  obtain ⟨_, step6, act6⟩ := o13_settle_cert tf.pf hj (room4.mono (by omega)) active settle
  have room6 := step6.room_after (need := 400) room4
  obtain ⟨_, s7, raw7, h⟩ := (bind_ok_iff ..).mp h
  have b7 := raw_effect (side := some side) tf.pf hj (room6.mono (by omega)) raw7
  obtain ⟨_, _, _, _, _, _, step7, _⟩ := AbstractTradeWire3.creditLegRaw_pres tf.pf hj side raw cur
    (act6 ▸ active) (room6.mono (by omega)) raw7
  have room7 := step7.room_after (need := 360) room6
  obtain ⟨_, s8, im, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨mem8, step8⟩ := requirePortfolioIm_stack _ _ _ (room7.mono (by omega)) im
  obtain ⟨_, v, debit, free⟩ := (bind_ok_iff ..).mp h
  exact (FinancialEffect.of_reads dx4 mk4).trans (b6.trans (b7.trans ((financial_stack pf mem8).trans
    ((raw_effect (side := none) pf hi (step8.room_after (room7.mono (by omega))) debit).trans
      (free_effect pf hi free)))))

theorem liquidate_active {input : Ptr} {s post : SvmState}
    {dex mkt victim liqTok mint vault tokProg : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (unpack : Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
      .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s)
    (run : handleLiquidate input s = .ok () post) :
    (Market.read s mkt.dataPtr).status = STATUS_ACTIVE := by
  obtain ⟨accs, middle, parsed, h⟩ := (bind_ok_iff ..).mp run
  rw [unpack] at parsed
  cases parsed
  obtain ⟨mode, -, h⟩ := bind_pureM_ok (loadOptU8_pure _ _ _) h
  obtain ⟨-, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨qty, -, h⟩ := bind_pureM_ok (loadOptU64_pure _ _ _) h
  obtain ⟨⟨⟩, -, h⟩ := bind_pureM_ok (checkDMP_pure dex mkt victim pid) h
  iterate 2 obtain ⟨⟨⟩, linked, h⟩ := bind_pureM_ok (PureM.requireKeyEq _ _ _) h
  obtain ⟨⟨⟩, -, h⟩ := bind_pureM_ok (vaultMint_pure _ _ _ _) h
  obtain ⟨⟨⟩, -, h⟩ := bind_pureM_ok (PureM.requireKeyNe _ _ _) h
  obtain ⟨active, -⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_loadU8_ok h)
  exact eq_of_beq active

end Percolator.Verify.AbstractCoreLiveLiqEffects
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreLiveLiqEffects."
