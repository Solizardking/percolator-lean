import Percolator.Verify.AbstractCoreNiTradeA

namespace Percolator.Verify.AbstractCoreNiTrade

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedCoreNoninterference
open Core.TradeAndLiqOps Core.Kernels Core.Kernels.Specs
open AbstractTradeWire1 AbstractTradeWire3 AbstractKernelInvPfl
open LeanSVM.Verify.AgaveAuto LeanSVM.Verify.MathSpecs
open AbstractTradeWire2 AbstractLiqMode1Base TypedLiqPhases TypedLiqId TypedLiqEnv4

/-- The liquidation fee needs only CPI policy for its memory frame and stack room. -/
theorem fee_frame {w : TypedWorld} {c metas signers ix ownerKey pflKey minCap}
    {b : TxSlotBundle c metas signers ix w.progId 7} {hCpi : VerifyCpiHandler}
    {sFeeIn sFee : SvmState} {cap lock liqFee slotIdx : UInt64}
    (hFlat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (accounts : DMPCtx c metas signers ix w.progId)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true) (hPol : CpiPolicyAgave w.progId hCpi)
    (hi : slotIdx.toNat < 8) (room : StackRoom sFeeIn (448 + 456))
    (cert : TxCert (b.sPreCpi hCpi) sFeeIn (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (capital : (PortfolioHeader.read sFeeIn (b.dataPtr 2)).capital = cap)
    (lockedMm : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm = lock)
    (hMP : TypedLiqMeta.MPq (b.sPreCpi hCpi) sFeeIn) (hLe : liqFee.toNat ≤ cap.toNat + lock.toNat)
    (hVM : checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi))
    (run : liqFeeBlock (b.dataPtr 0) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) slotIdx) cap lock liqFee
      (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (AccountView.keyPtr (b.slotPtr 0))
      sFeeIn = .ok () sFee) :
    ∃ ds : List Nat,
      (∀ j, j ∈ ds → j = 3 ∨ j = 5) ∧
      (∀ {sPost : SvmState} {ex : List Nat}, MemStackOr sFee sPost (DirtyData b ex) →
        (∀ j ∈ ex, j < 3 ∨ j = 7) →
        (∀ j (hj : j < metas.length), j ∈ ds → (metas[j]'hj).key ≠ pflKey) ∨
        (∀ a, c.accts pflKey = some a → ∃ a', (commitTx c metas signers sPost).accts pflKey = some a' ∧
          a'.owner = a.owner ∧ a'.data = a.data)) ∧
      MemStackOr (b.sPreCpi hCpi) sFee
        (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots ds x) ∨ x.toNat < ACC_MEM_LO.toNat) ∧
      StackRoom sFee 456 := by
  obtain ⟨old, hold, live, -⟩ := hFlat
  have acct (i : Fin 7) (eq : b.key i = pflKey) : b.acct i = old :=
    (congrArg c.acctOrEmpty eq).trans (acctOrEmpty_eq_of_lookup hold)
  have prefixFrame : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]) :=
    cert.1.weaken fun _ => pflFoot_inDirty b hnd accounts
  rcases liqFeeBlock_readback pf hi _ _ liqFee _ _ _ _ _ capital lockedMm hLe run with
    ⟨-, rfl⟩ | ⟨_, sD, _, _, ctxD, _, _, _, _, _, _, _, _, runtime, hspD, hCPI⟩
  · exact ⟨[], nofun, fun _ _ => Or.inl nofun,
      prefixFrame.weaken (fun _ => Or.inl ∘ Or.inl ∘ dirty_lift), room.mono (by omega)⟩
  · have frame := prefixFrame.trans_same ((ctxD.w.weaken fun _ h => wall_pflFoot pf hi h).weaken
      fun _ => pflFoot_inDirty b hnd accounts)
    obtain ⟨tok, hOwn5, _⟩ := TypedVaultWire.checkDexVaultAndMint_tok_vault b hnd hVM
    have frameD : MemStackOr b.sPre sD (TxCommitFrame.dirtyData b ([0, 1, 2] : List (Fin 7))) := frame
    have seed := FrameAuto.slot_subspan (b := b) (i := 0) (off := ABI.accKeyOffset) (w := 32) (hnd 0)
      (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))
    have hb := (room.of_sp_eq hspD).mono (by decide : 449 ≤ 448 + 456)
    have caller : sD.callerProgramId = pubkeyToBytes w.progId :=
      runtime.2.trans (hMP.2.trans (serializeTx_resets_runtime c metas signers ix w.progId).2.2.2.2)
    have policy : CpiPolicyAgave (bytesToPubkey sD.callerProgramId) sD.cpiHandler := by
      rwa [caller, bytesToPubkey_pubkeyToBytes, runtime.1.trans hMP.1]
    have hdr (i : Fin 7) := b.slot_hdr_info_of_unchanged (hnd i) (b.hdr_unchanged_of_inDirtyDataSlots frame (hnd i))
    rcases tok with tok | hTok22
    · let slots : TxCommitFrame.TransferSlots b :=
        ⟨6, 5, 4, 3, 5, hnd 6, hnd 5, hnd 4, hnd 3, hnd 5, by decide, tok⟩
      have ctx := TransferContext.of_bundle slots frameD
      obtain ⟨post, cpiFrame, _, hstk, _⟩ := SplTransferAuto.spl_transfer_checked_signed_postgen_spec policy hb
        (SplTransferAuto.TransferGeometry.of_context ctx).1 (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1)
        (FrameAuto.slot_spanValid seed (hnd 0)).2 (fun _ => ctx.disjoint) hCPI
      obtain ⟨_, _, _, _, lenSrc, lenDst, _⟩ := post.pre
      have z5 := (readAccDataLen_of_dataFrame frameD (hnd 5)).symm.trans (congrArg UInt64.toNat lenSrc)
      have z3 := (readAccDataLen_of_dataFrame frameD (hnd 3)).symm.trans (congrArg UInt64.toNat lenDst)
      have mem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
        fun x hx => TxCommitFrame.transfer_slotFrame (hnd 5) (hnd 3) post.frame x
          (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))
      refine ⟨[5, 3], fun j h => (by simpa using h : j = 5 ∨ j = 3).symm, ?_,
        (frame.trans mem).weaken (fun _ h => h.elim (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr)),
        StackStep.room_after (need := 456) (k := 448) ((room.of_sp_eq hspD).mono (by omega))
          ⟨Nat.le_of_eq ((congrArg UInt64.toNat hstk).trans
            (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1))).symm, cpiFrame.spLe⟩⟩
      intro _ _ _ _
      refine Or.inl fun j hj mem eq => ?_
      rcases (by simpa using mem : j = 5 ∨ j = 3) with rfl | rfl
      · exact (by decide : 165 ≠ portfolioLayout.totalSize.toNat) (z5.symm.trans (acct 5 eq ▸ live.2.1))
      · exact (by decide : 165 ≠ portfolioLayout.totalSize.toNat) (z3.symm.trans (acct 3 eq ▸ live.2.1))
    · obtain ⟨hstk, _, _, hFr, hKeep, _, _⟩ := AbstractToken2022VaultCpi.tokenTransferCheckedSigned_tok22_frame
        b hnd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide) (by decide) (by decide) (Or.inl rfl)
        hPol w.hProgNe2022 frameD (runtime.1.trans hMP.1) caller (runtime.3.trans hMP.3) hb.1 hb.2
        (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
        ((hdr 6).1.trans hTok22) hCPI
      have mem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
        fun x hx => hFr x (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))
      refine ⟨[5, 3], fun j h => (by simpa using h : j = 5 ∨ j = 3).symm, ?_,
        (frame.trans mem).weaken (fun _ h => h.elim (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr)),
        StackStep.room_after (need := 456) (k := 448) ((room.of_sp_eq hspD).mono (by omega))
          ⟨Nat.le_of_eq ((congrArg UInt64.toNat hstk).trans
            (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1))).symm,
            Nat.le_trans (Nat.le_of_eq ((congrArg UInt64.toNat hstk).trans
              (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1)))) (Nat.sub_le _ _)⟩⟩
      intro sPost ex tail slots
      by_cases k3 : b.key 3 = pflKey
      · refine Or.inr fun a ha => ?_
        have clEx : (3 : Nat) ∉ ex := fun h => by
          have := slots 3 h
          omega
        have fit3 := Nat.le_refl (88 + (b.acct 3).data.size)
        have hNot22 : accOwner sD (b.slotPtr 3) ≠ splToken2022ProgId := by
          change accOwner sD (b.slotPtr (3 : Fin 7).val) ≠ splToken2022ProgId
          rw [(hdr 3).2.1, acct 3 k3, live.1]
          exact w.hProgNe2022
        refine k3 ▸ (TypedVaultWire.commit_slot_unchanged_of_mem b (hnd 3) fun x hx => ?_).1 a (k3.symm ▸ ha)
        have hSub := TypedVaultWire.span_owner_or_data_sub_slot b (hnd 3) hx
        have hPostFee := mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl)
          (Nat.lt_of_lt_of_le (3 : Fin 7).isLt b.hLen) (b.hNonDup 3 (hnd 3)) nofun (Or.inl clEx) fit3 hSub
        have hDPre := mem_clean (ds1 := []) (frameD.weaken fun _ => Or.inl ∘ Or.inl ∘ dirty_lift)
          (Nat.lt_of_lt_of_le (3 : Fin 7).isLt b.hLen) (b.hNonDup 3 (hnd 3)) nofun (Or.inl (by decide)) fit3 hSub
        exact hPostFee.trans ((hKeep 3 hNot22 x hx).trans hDPre)
      · refine Or.inl fun j hj mem eq => ?_
        rcases (by simpa using mem : j = 5 ∨ j = 3) with rfl | rfl
        · exact w.hProgNe2022 (live.1.symm.trans (acct 5 eq ▸ hOwn5.trans hTok22))
        · exact k3 eq

/-- Liquidation checks a non-flat active victim before running settlement. -/
theorem liquidate_victim_excludes_protected
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pflKey : Pubkey} {minCap : Nat}
    {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hFlat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (b : TxSlotBundle c metas signers ix w.progId 7)
    (P : DMPCtx c metas signers ix w.progId)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hp : c.accts (b.key 2) = some P.oP)
    (agree : DataAgrees b.sPre (b.dataPtr 2) P.oP)
    {slice : LeanSVM.ByteSlice}
    (unpack : LiquidateBaseAccs.unpack ACC_MEM_LO (b.sPreCpi hCpi) =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3,
        b.slotPtr 4, b.slotPtr 5, b.slotPtr 6, slice, b.progIdPtr) (b.sPreCpi hCpi))
    (run : handleLiquidate ACC_MEM_LO (b.sPreCpi hCpi) = .ok () sPost) : b.key 2 ≠ pflKey := by
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, tok, mint, vault, prog, data, pid, mode, side, n, qty, raw,
    idx, cur, mid, shortfall, ctx, sIn, sSettle, sD4, sFresh, head, _, _⟩ :=
    AbstractCoreExactRules.handleLiquidate_trigger_and_exact_fee room
      (fun _ _ _ _ _ _ _ _ _ parsed _ => by
        cases unpack.symm.trans parsed
        exact pf) run
  obtain ⟨settled, _, _, _, _, _, _, _, hi, nonflat, _⟩ := head
  obtain ⟨parsed, _, clock, _, found, hSide, _⟩ := settled
  cases unpack.symm.trans parsed
  obtain ⟨mem, _, _⟩ := getClockSlot_stk (room.mono (by omega)) clock
  have sideEq := ((rawLoadU8_ok_iff ..).mp hSide).1
  have act := o10_first (findLegLoop_spec _ _ _ _ _ _ found).2 hi
  have read := chain_leg_eq_read pf.vp agree hi
  rw [UInt64.ofNat_toNat] at read
  have same := Leg.read_eq_of_memStackOr (pf.leg hi).vl mem (fun _ _ h => h)
  apply active_leg_excludes_protected hFlat hp ⟨idx.toNat, hi⟩
  · rw [read]
    exact fun zero => act (show (Leg.read sIn (legPtrAt (b.dataPtr 2) idx)).active = 0 from same ▸ zero)
  · rw [read]
    refine fun flat => nonflat (sideEq ▸ ?_)
    exact show (Leg.read sIn (legPtrAt (b.dataPtr 2) idx)).side = SIDE_FLAT from same ▸ flat

end Percolator.Verify.AbstractCoreNiTrade

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreNiTrade."
