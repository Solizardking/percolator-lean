/-
  Percolator.Verify.AbstractOpenOwnerLiqFee — Liquidation mode-0/mode-1 owner preservation
  and Token-2022/SPL liquidation-fee CPI staging (`openFeeStage`).
-/
import Percolator.Verify.AbstractOpenOwnerBandFrame
import Percolator.Verify.AbstractOpenOwnerTok22
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractOpenOwnerLiqFee

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open Percolator TypedChainComposition TypedCoreNoninterference TypedCoreOwnerScopedNi
open Core.Kernels Core.Kernels.Specs Core.TradeAndLiqOps
open AbstractCoreExactRules AbstractTradeWire1 AbstractTradeWire2 AbstractTradeWire3 AbstractKernelInvPfl
open TypedLiqPhases TypedLiqId AbstractLiqMode1Base TypedLiqEnv4 AgaveAuto TxCommitFrame
open AbstractOpenOwnerBase AbstractOpenOwnerTok22 AbstractOpenOwnerBandFrame

private theorem openDebitFreeOwner
    {d m p i raw cur : Ptr} {s t : SvmState} (pf : PFrame d m p)
    (hi : i.toNat < 8) (room : StackRoom s 40)
    (run : debitFreeK m p i raw cur s = .ok () t) :
    (PortfolioHeader.read t p).owner = (PortfolioHeader.read s p).owner ∧ StackStep s t 40 := by
  obtain ⟨_, mid, debit, free⟩ := (bind_ok_iff ..).mp run
  obtain ⟨owner, step⟩ := openRawLegOwner (side := none) pf hi room debit
  have facts := freeLegIfEmpty_pres pf hi free
  exact ⟨(congrArg PortfolioHeader.owner facts.2.2.1).trans owner,
    StackStep.of_sp step facts.2.2.2.2.2.2.1⟩

theorem openMode0Owner
    {d m p i raw cur : Ptr} {side : UInt8} {s t : SvmState} (pf : PFrame d m p)
    (hi : i.toNat < 8) (room : StackRoom s 104)
    (run : mode0Phase m p i side raw cur s = .ok () t) :
    (PortfolioHeader.read t p).owner = (PortfolioHeader.read s p).owner ∧ StackStep s t 104 := by
  replace run := bind_loadU8_ok run
  rw [← ite_bind_solana, ← ite_bind_solana] at run
  obtain ⟨_, mid, call, tail⟩ := (bind_ok_iff ..).mp run
  obtain ⟨step, kept⟩ : StackStep s mid 64 ∧ Q2 d m p s mid :=
    IdK.run (hr := fun _ => room.mono (by omega)) (hok := call) (by
      have c := cl2 pf
      apply IdK.mono
      unfold adlActive proportionalOiForRawU64 deriveAdlU64
      ikunf
      repeat' first
      | exact close_idk_long pf _ _
      | exact close_idk_short pf _ _
      | ik2s
      | omega)
  obtain ⟨owner, finish⟩ := openDebitFreeOwner pf hi (step.room_after (need := 40) room) tail
  have header : PortfolioHeader.read mid p = PortfolioHeader.read s p := by
    refine PortfolioHeader.read_eq_of_mem_agree (pf.vp.mono (by decide)) fun x hx =>
      (kept x (Or.inl ?_)).symm
    exact inSpan_mono (Nat.le_refl _) (Nat.add_le_add_left (by decide) _) hx
  exact ⟨owner.trans (congrArg PortfolioHeader.owner header), (step.trans finish).mono (by omega)⟩

theorem openMode1Owner
    {dex mkt pfl lq : AccountView} {i : UInt64} {s t : SvmState}
    {side : UInt8} {raw cur mid fresh oi : UInt64}
    (pf : PFrame dex.dataPtr mkt.dataPtr pfl.dataPtr) (hi : i.toNat < 8)
    (tf : TakerFrameU dex.dataPtr mkt.dataPtr pfl.dataPtr lq.dataPtr mkt.keyPtr)
    (room : StackRoom s 456)
    (run : mode1Rest dex mkt pfl lq side raw cur mid fresh i oi s = .ok () t) :
    (PortfolioHeader.read t pfl.dataPtr).owner = (PortfolioHeader.read s pfl.dataPtr).owner ∧
      StackStep s t 456 := by
  refine ⟨?_, (mode1_rest pf hi tf room run).2.2.1⟩
  obtain ⟨_, s4, alloc, tail⟩ := (bind_ok_iff ..).mp (bind_require_ok run).2
  obtain ⟨bound, _, _, _, frame4⟩ := findOrAllocLegSlot_preserves_lockedMm tf.pf tf.keyDisj tf.keyNW s s4 alloc
  obtain ⟨_, active, _, _, _, _, sp4, _⟩ := findOrAllocLegSlot_pres tf.pf _ _ alloc
  have room4 := room.of_sp_eq sp4
  obtain ⟨_, s6, settle, tail⟩ := (bind_ok_iff ..).mp (bind_require_ok (bind_loadU8_ok tail)).2
  obtain ⟨_, _, _, active6, _, _, step6, _⟩ :=
    settleAndRefreshLeg_pres tf.pf bound cur active (room4.mono (by omega)) settle
  have room6 := step6.room_after (need := 400) room4
  obtain ⟨_, s7, credit, tail⟩ := (bind_ok_iff ..).mp tail
  have room7 :=
    (creditLegRaw_pres tf.pf bound side raw cur (active6 ▸ active)
      (room6.mono (by omega)) credit).2.2.2.2.2.2.1.room_after (need := 360) room6
  obtain ⟨_, s8, im, tail⟩ := (bind_ok_iff ..).mp tail
  obtain ⟨frame8, step8⟩ := requirePortfolioIm_stack _ _ _ (room7.mono (by omega)) im
  have frame : MemStackOr s s8 (PflFoot dex.dataPtr mkt.dataPtr lq.dataPtr) :=
    ((frame4.trans_same ((o13_settle_cert tf.pf bound (room4.mono (by omega)) active settle).1).1).trans_same
      (creditLegRaw_preserves_inv tf.pf bound s6 s7 (room6.mono (by omega)) credit).2.2.2).trans_same
      (frame8.weaken fun _ hit => hit.elim)
  exact (openDebitFreeOwner pf hi (step8.room_after (need := 40) room7) tail).1.trans
    (congrArg PortfolioHeader.owner (pfl_read_frame pf frame (pflFoot_disj pf tf.disj)).1)

private theorem openFeeQuiet {α : Type} {op : SolanaM α} {s t u : SvmState} {a : α}
    (md : TypedLiqMeta.MPq s t ∧ t.stackSp = s.stackSp) (pres : SvmMetaPres op)
    (priv : TypedLiqMeta.PrivPres op) (run : op t = .ok a u) (same : u.stackSp = t.stackSp) :
    TypedLiqMeta.MPq s u ∧ u.stackSp = s.stackSp :=
  ⟨md.1.trans (.of_pres pres priv run), same.trans md.2⟩

private theorem openFeeReadback
    {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (freeCap legLock liqFee : UInt64) (t1 t2 t3 t4 t5 : Ptr) {s sF : SvmState}
    (hH : (PortfolioHeader.read s p).capital = freeCap)
    (hL : (Leg.read s (legPtrAt p slotIdx)).lockedMm = legLock)
    (hLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (h : liqFeeBlock d p (legPtrAt p slotIdx) freeCap legLock liqFee t1 t2 t3 t4 t5 s = .ok () sF) :
    (liqFee = 0 ∧ sF = s) ∨
    (0 < liqFee.toNat ∧ ∃ (sD : SvmState) (H' : PortfolioHeader) (L' : Leg),
      Ctx s sD d m p (legPtrAt p slotIdx) (feeDex (Dex.read s d) liqFee) (Market.read s m) H' L' ∧
      H'.owner = (PortfolioHeader.read s p).owner ∧ H'.magic = (PortfolioHeader.read s p).magic ∧
      H'.dex = (PortfolioHeader.read s p).dex ∧
      L'.active = (Leg.read s (legPtrAt p slotIdx)).active ∧
      H'.capital.toNat + (feeFreeOf liqFee freeCap).toNat = freeCap.toNat ∧
      H'.totalLockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat =
        (PortfolioHeader.read s p).totalLockedMm.toNat ∧
      L'.lockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat = legLock.toNat ∧
      liqFee.toNat ≤ (Dex.read s d).totalCapital.toNat ∧ liqFee.toNat ≤ (Dex.read s d).vaultBalance.toNat ∧
      TypedLiqMeta.MPq s sD ∧ sD.stackSp = s.stackSp ∧
      LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 liqFee (Dex.read s d).decimals TAG_DEX_VAULT t5
        (Dex.read s d).vaultBump sD = .ok () sF) := by
  have f := pf.leg hi
  have c := Ctx.init (s := s) (d := d) (m := m) (p := p) (lp := legPtrAt p slotIdx)
  unfold liqFeeBlock at h
  refine if hp : liqFee > 0 then Or.inr ⟨UInt64.lt_iff_toNat_lt.mp hp, ?_⟩ else
    Or.inl ⟨u64_eq_zero_of_not_pos hp, ((pure_ok_iff ..).mp (by simpa only [hp, ↓reduceIte] using h)).2⟩
  unfold feeFreeOf
  have hff := minU_toNat liqFee freeCap
  unfold minU at hff
  have md : TypedLiqMeta.MPq s s ∧ s.stackSp = s.stackSp := ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  by_cases hf : (if liqFee < freeCap then liqFee else freeCap) > 0
  all_goals by_cases hl : liqFee - (if liqFee < freeCap then liqFee else freeCap) > 0
  all_goals simp only [hp, hf, hl, ↓reduceIte] at h
  iterate 2
    setH PortfolioHeader.read_after_set_capital
    have md := openFeeQuiet md (SvmMetaPres.st64 _ _ _) (TypedLiqMeta.PrivPres.st64 _ _ _) hk (storeU64_sp hk)
    rotate_left
  iterate 2
    setL Leg.read_after_set_lockedMm
    have md := openFeeQuiet md (SvmMetaPres.st64 _ _ _) (TypedLiqMeta.PrivPres.st64 _ _ _) hk (storeU64_sp hk)
    sbH PortfolioHeader.read_after_sub_totalLockedMm
    have md := openFeeQuiet md (SvmMetaPres.sub64 _ _ _ _) (TypedLiqMeta.PrivPres.sub64 _ _ _ _) hk (subU64At_sp hk)
    rotate_left 2
  all_goals
    sbD Dex.read_after_sub_totalCapital
    have md := openFeeQuiet md (SvmMetaPres.sub64 _ _ _ _) (TypedLiqMeta.PrivPres.sub64 _ _ _ _) hk (subU64At_sp hk)
    sbD Dex.read_after_sub_vaultBalance
    have md := openFeeQuiet md (SvmMetaPres.sub64 _ _ _ _) (TypedLiqMeta.PrivPres.sub64 _ _ _ _) hk (subU64At_sp hk)
    getD Dex.get_decimals_ok_iff
    getD Dex.get_vaultBump_ok_iff
    refine ⟨_, _, _, c, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ‹_›, ‹_›, md.1, md.2, h⟩
    all_goals u64_arith

private theorem openFeeCpi
    {w : TypedWorld} {c metas signers ix} {b : TxSlotBundle c metas signers ix w.progId 7}
    {cpi : VerifyCpiHandler} {sD sFee : SvmState} {amount : UInt64} {decimals bump : UInt8}
    (hnd : ∀ i, b.nonDup i = true) (policy : CpiPolicyAgave w.progId cpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId cpi)
    (frame : MemStackOr b.sPre sD (dirtyData b ([0, 1, 2] : List (Fin 7))))
    (runtime : sD.cpiHandler = cpi ∧ sD.callerProgramId = pubkeyToBytes w.progId ∧
      sD.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (room : StackRoom sD 904) (token : b.key 6 = splTokenProgId ∨ b.key 6 = splToken2022ProgId)
    (run : LeanSVM.CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4)
      (b.slotPtr 3) (b.slotPtr 5) amount decimals TAG_DEX_VAULT
      (AccountView.keyPtr (b.slotPtr 0)) bump sD = .ok () sFee) :
    MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) ∧
    StackRoom sFee 456 ∧
    (∀ j : Fin 7, j = 3 ∨ j = 5 → IsPflAcct w.progId (b.acct j) → ∀ x,
      inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x →
      sFee.mem x = sD.mem x) := by
  have seed := FrameAuto.slot_subspan (b := b) (i := 0) (off := ABI.accKeyOffset) (w := 32) (hnd 0)
    (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))
  have hb := room.mono (by decide : 449 ≤ 904)
  have pol : CpiPolicyAgave (bytesToPubkey sD.callerProgramId) sD.cpiHandler := by
    rwa [runtime.1, runtime.2.1, bytesToPubkey_pubkeyToBytes]
  have hdr (i : Fin 7) := b.slot_hdr_info_of_unchanged (hnd i)
    (b.hdr_unchanged_of_inDirtyDataSlots frame (hnd i))
  rcases token with token | token
  · let slots : TransferSlots b :=
      ⟨6, 5, 4, 3, 5, hnd 6, hnd 5, hnd 4, hnd 3, hnd 5, by decide, token⟩
    have ctx := TransferContext.of_bundle slots frame
    obtain ⟨out, cpiFrame, _, stackEq, _⟩ := SplTransferAuto.spl_transfer_checked_signed_postgen_spec pol hb
      (SplTransferAuto.TransferGeometry.of_context ctx).1 (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1)
      (FrameAuto.slot_spanValid seed (hnd 0)).2 (fun _ => ctx.disjoint) run
    refine ⟨(fun x hx => transfer_slotFrame (hnd 5) (hnd 3) out.frame x
      (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))),
      StackStep.room_after (need := 456) (k := 448) room
        ⟨Nat.le_of_eq ((congrArg UInt64.toNat stackEq).trans
          (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1))).symm, cpiFrame.spLe⟩, ?_⟩
    obtain ⟨_, _, _, _, src, dst, _⟩ := out.pre
    have z5 := (readAccDataLen_of_dataFrame frame (hnd 5)).symm.trans (congrArg UInt64.toNat src)
    have z3 := (readAccDataLen_of_dataFrame frame (hnd 3)).symm.trans (congrArg UInt64.toNat dst)
    intro j choice live
    have size : (b.acct j).data.size = 165 := choice.elim (· ▸ z3) (· ▸ z5)
    exact False.elim ((by decide : (165 : Nat) ≠ portfolioLayout.totalSize.toNat)
      (size.symm.trans live.2.1))
  · obtain ⟨stackEq, _, _, foot, keep, _, _⟩ := AbstractToken2022VaultCpi.tokenTransferCheckedSigned_tok22_frame
      b hnd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide) (by decide) (by decide) (Or.inl rfl)
      policy w.hProgNe2022 frame runtime.1 runtime.2.1 runtime.2.2 hb.1 hb.2
      (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
      ((hdr 6).1.trans token) run
    refine ⟨(fun x hx => foot x (Nat.le_of_not_lt fun h => hx (.inr (.inr h)))
      fun h => hx (.inr (.inl h))), StackStep.room_after (need := 456) (k := 448) room
        ⟨Nat.le_of_eq ((congrArg UInt64.toNat stackEq).trans
          (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1))).symm,
        Nat.le_trans (Nat.le_of_eq ((congrArg UInt64.toNat stackEq).trans
          (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1)))) (Nat.sub_le _ _)⟩, ?_⟩
    have keep := tok22_transferSigned_preserves_non22_slot b hnd
      (src := 5) (dst := 3) (mint := 4) (auth := 5) frame h22 runtime.1 hb.1 hb.2
      ((hdr 6).1.trans token) run
    intro j _ live
    apply keep j
    rw [(hdr j).2.1, live.1]
    exact w.hProgNe2022

theorem openFeeStage
    {w : TypedWorld} {c metas signers ix} {b : TxSlotBundle c metas signers ix w.progId 7}
    {cpi : VerifyCpiHandler} {sFeeIn sFee : SvmState} {cap lock fee idx : UInt64}
    (P : DMPCtx c metas signers ix w.progId)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true) (policy : CpiPolicyAgave w.progId cpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId cpi)
    (hi : idx.toNat < 8) (room : StackRoom sFeeIn 904)
    (cert : TxCert (b.sPreCpi cpi) sFeeIn (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (capital : (PortfolioHeader.read sFeeIn (b.dataPtr 2)).capital = cap)
    (locked : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) idx)).lockedMm = lock)
    (metadata : TypedLiqMeta.MPq (b.sPreCpi cpi) sFeeIn) (bound : fee.toNat ≤ cap.toNat + lock.toNat)
    (vm : checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      (b.sPreCpi cpi) = .ok () (b.sPreCpi cpi))
    (run : liqFeeBlock (b.dataPtr 0) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) idx) cap lock fee
      (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (AccountView.keyPtr (b.slotPtr 0))
      sFeeIn = .ok () sFee) :
    MemStackOr (b.sPreCpi cpi) sFee
      (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots [5, 3] x) ∨ x.toNat < ACC_MEM_LO.toNat) ∧
    StackRoom sFee 456 ∧ DMId (b.sPreCpi cpi) sFee (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) ∧
    (PortfolioHeader.read sFee (b.dataPtr 2)).owner = (PortfolioHeader.read sFeeIn (b.dataPtr 2)).owner ∧
    (∀ j : Fin 7, j = 3 ∨ j = 5 → IsPflAcct w.progId (b.acct j) → ∀ x,
      inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x →
      sFee.mem x = b.sPre.mem x) := by
  have prefixFrame : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]) :=
    cert.1.weaken fun _ => pflFoot_inDirty b hnd P
  have preKeep {t : SvmState}
      (frame : MemStackOr b.sPre t (dirtyData b ([0, 1, 2] : List (Fin 7))))
      (j : Fin 7) (choice : j = 3 ∨ j = 5) {x : Ptr}
      (hx : inSpanNat (b.slotPtr j.val + 40) (48 + (b.acct j).data.size) x) :
      t.mem x = b.sPre.mem x := by
    apply mem_clean (ds1 := []) (frame.weaken fun _ => Or.inl ∘ Or.inl ∘ dirty_lift)
      (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j)) nofun (Or.inl ?_)
      (Nat.le_refl _) (open_full_span_sub_slot b (hnd j) hx)
    rcases choice with rfl | rfl
    all_goals decide
  rcases openFeeReadback pf hi _ _ fee _ _ _ _ _ capital locked bound run with
    ⟨_, rfl⟩ | ⟨_, sD, H, L, ctx, own, magic, dex, _, _, _, _, _, _, runtime, stackEq, cpiRun⟩
  · exact ⟨prefixFrame.weaken (fun _ => Or.inl ∘ Or.inl ∘ dirty_lift), room.mono (by omega),
      cert.2.1, rfl, fun j choice _ x hx => preKeep prefixFrame j choice hx⟩
  · have frame := prefixFrame.trans_same ((ctx.w.weaken fun _ h => wall_pflFoot pf hi h).weaken
      fun _ => pflFoot_inDirty b hnd P)
    obtain ⟨tok, _, _⟩ := TypedVaultWire.checkDexVaultAndMint_tok_vault b hnd vm
    obtain ⟨mem, roomFee, keep⟩ := openFeeCpi hnd policy h22 frame
      ⟨runtime.1.trans metadata.1, runtime.2.trans (metadata.2.trans
        (serializeTx_resets_runtime c metas signers ix w.progId).2.2.2.2), runtime.3.trans metadata.3⟩
      (room.of_sp_eq stackEq) tok cpiRun
    have clear (i : Fin 7) (clean : i.val ∉ ([5, 3] : List Nat)) {sz : UInt64}
        (fit : sz.toNat ≤ (b.acct i).data.size) (x : Ptr) (hx : inSpan (b.dataPtr i.val) sz x) :
        ¬ (b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
      have r := FrameAuto.slot_data_span (hnd i) (Nat.le_add_right_of_le fit)
      slot_avoid b (ds0 := []) (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i)) clean
        ⟨Nat.le_trans r.1 hx.1, Nat.lt_of_lt_of_le hx.2 r.2⟩ (Or.inl nofun) ∘ Or.imp_left Or.inr
    have eD := Dex.read_eq_of_memStackOr pf.vd mem (clear 0 (by decide) (size_le P.hD P.szD))
    have eM := Market.read_eq_of_memStackOr pf.vm mem (clear 1 (by decide) (size_le P.hM P.szM))
    have eH := (pfl_read_frame pf mem (clear 2 (by decide) (size_le P.hP P.szP))).1
    exact ⟨(frame.trans mem).weaken (fun _ h => h.elim
      (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr)), roomFee,
      cert.2.1.trans (DMId.trans ⟨ctx.rd ▸ rfl, ctx.rm ▸ rfl, ctx.rm ▸ rfl,
        ctx.rh ▸ magic, ctx.rh ▸ dex⟩ (dmid_of_reads eD eM eH)),
      (congrArg PortfolioHeader.owner eH).trans ((congrArg PortfolioHeader.owner ctx.rh).trans own),
      fun j choice live x hx => (keep j choice live x hx).trans (preKeep frame j choice hx)⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenOwnerLiqFee."
end Percolator.Verify.AbstractOpenOwnerLiqFee
