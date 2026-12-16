import Percolator.Verify.AbstractVaultLpCoreFrame
import Percolator.Verify.AbstractTradeWire2
import Percolator.Verify.AbstractExactCoreSpecSettleRel

/-! Mode-1 keeper identity/IM preservation and fee-stage foreign-account frame (Issue #131). -/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpMode1Pres

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTransferAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AgaveAuto
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractKernelInvPfl
open Percolator.Verify.AbstractTradeWire1 Percolator.Verify.AbstractTradeWire2 Percolator.Verify.AbstractTradeWire3
open Percolator.Verify.TypedLiqPhases Percolator.Verify.AbstractLiqMode1Base Percolator.Verify.TypedLiqId

/-- Header identity fields (`owner` and `matcherCtx`) preserved on a portfolio pointer `p`. -/
def PflOwnerMatcherKept (p : Ptr) (s t : SvmState) : Prop :=
  (PortfolioHeader.read t p).owner = (PortfolioHeader.read s p).owner ∧
  (PortfolioHeader.read t p).matcherCtx = (PortfolioHeader.read s p).matcherCtx

theorem PflOwnerMatcherKept.trans {p : Ptr} {s u t : SvmState}
    (h1 : PflOwnerMatcherKept p s u) (h2 : PflOwnerMatcherKept p u t) : PflOwnerMatcherKept p s t :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem PflOwnerMatcherKept.of_hdr {p : Ptr} {s t : SvmState}
    (h : PortfolioHeader.read t p = PortfolioHeader.read s p) : PflOwnerMatcherKept p s t :=
  ⟨congrArg PortfolioHeader.owner h, congrArg PortfolioHeader.matcherCtx h⟩

private theorem creditLegRaw_om {d m p : Ptr} (pf : PFrame d m p)
    {i : UInt64} (hi : i.toNat < 8) (side : UInt8) (raw cur : UInt64)
    {s t : SvmState} (hSp : StackRoom s 40)
    (h : creditLegRaw m p i side raw cur s = .ok () t) :
    PflOwnerMatcherKept p s t := by
  rw [PflOwnerMatcherKept,
    (AbstractExactCoreSpecLiqLeg.creditLegRaw_exact pf hi side raw cur Ctx.init hSp h).1.rh]
  exact ⟨rfl, rfl⟩

private theorem settleAndRefreshLeg_om {d m p : Ptr} (pf : PFrame d m p)
    {i : UInt64} (hi : i.toNat < 8) {cur ret : UInt64} {ab : Bool}
    {s t : SvmState} (hSp : StackRoom s 56)
    (run : settleAndRefreshLeg d m p i cur ab s = .ok ret t) :
    PflOwnerMatcherKept p s t := by
  rw [PflOwnerMatcherKept,
    (AbstractExactCoreSpecSettleRel.settleAndRefreshLeg_exact pf hi cur ab Ctx.init hSp run).2.1.ctx.rh]
  simp only [AbstractExactCoreSpecSettleRelModel.settleM, AbstractExactCoreSpecSettleRelModel.tailR,
    AbstractExactCoreSpecLiqModel.syncH, AbstractExactCoreSpecSettleRelModel.winH,
    AbstractExactCoreSpecSettleRelModel.kR]
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

/-- Compiled `mode1Rest` preserves keeper `owner`/`matcherCtx` and proves post-takeover IM. -/
theorem mode1Rest_keeper_owner_matcher_im {dex mkt pfl lq : AccountView} {slotIdx : UInt64}
    (pf : PFrame dex.dataPtr mkt.dataPtr pfl.dataPtr) (hi : slotIdx.toNat < 8)
    (tf : TakerFrameU dex.dataPtr mkt.dataPtr pfl.dataPtr lq.dataPtr mkt.keyPtr)
    {sFee sPost : SvmState} (hSp : StackRoom sFee 456)
    {side : UInt8} {rawClose curSlot mid freshCtx oi : UInt64}
    (h : mode1Rest dex mkt pfl lq side rawClose curSlot mid freshCtx slotIdx oi sFee = .ok () sPost) :
    PflOwnerMatcherKept lq.dataPtr sFee sPost ∧
    (PortfolioHeader.read sPost lq.dataPtr).totalIm.toNat ≤
      (PortfolioHeader.read sPost lq.dataPtr).capital.toNat +
      (PortfolioHeader.read sPost lq.dataPtr).totalLockedMm.toNat := by
  obtain ⟨_, s4, hfind, h⟩ := (bind_ok_iff ..).mp (bind_require_ok h).2
  obtain ⟨hs8, hA4, hHq, _, _, _, hsp4, _⟩ := findOrAllocLegSlot_pres tf.pf _ _ hfind
  have hR4 := hSp.of_sp_eq hsp4
  obtain ⟨_, s6, hset, h⟩ := (bind_ok_iff ..).mp (bind_require_ok (bind_loadU8_ok h)).2
  obtain ⟨_, _, _, a6, _, _, st6, _⟩ := settleAndRefreshLeg_pres tf.pf hs8 curSlot hA4 (hR4.mono (by omega)) hset
  have k6 := settleAndRefreshLeg_om tf.pf hs8 (hR4.mono (by omega)) hset
  have hR6 := st6.room_after (need := 400) hR4
  obtain ⟨_, s7, hcr, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, _, _, _, _, st7, _⟩ :=
    creditLegRaw_pres tf.pf hs8 side rawClose curSlot (a6 ▸ hA4) (hR6.mono (by omega)) hcr
  have k7 := creditLegRaw_om tf.pf hs8 side rawClose curSlot (hR6.mono (by omega)) hcr
  have hR7 := st7.room_after (need := 360) hR6
  obtain ⟨_, s8, hIm, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hm8, st8⟩ := requirePortfolioIm_stack _ _ _ (hR7.mono (by omega)) hIm
  have hImOk := (AbstractTradeAndLiqSpecs.requirePortfolioIm_header hIm).2
  have hHdr8 := (pfl_read_frame tf.pf hm8 (fun _ _ bad => bad)).1
  obtain ⟨_, _, hW9, _, _, _, _⟩ := debitFree_id_frame_gsum pf hi rawClose curSlot (st8.room_after (need := 40) hR7) h
  have hHdr9 := (pfl_read_frame tf.pf hW9 (pflFoot_disj tf.pf (spansDisjoint_symm tf.disj))).1
  refine ⟨(((PflOwnerMatcherKept.of_hdr hHq).trans k6).trans k7).trans
    (PflOwnerMatcherKept.of_hdr (hHdr9.trans hHdr8)), ?_⟩
  rwa [hHdr9]

/-- Compiled `liqFeeBlock` preserves `owner`, `dataLen`, `data` of non-SPL/2022 slots 3 and 5. -/
theorem feeBlock_foreign_keep {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {b : TxSlotBundle c metas signers ix w.progId 7} {hCpi : VerifyCpiHandler}
    {sFeeIn sFee : SvmState} {cap lock liqFee idx : UInt64}
    (P : DMPCtx c metas signers ix w.progId) (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true) (hPol : CpiPolicyAgave w.progId hCpi)
    (hi : idx.toNat < 8) (room : StackRoom sFeeIn 904)
    (cert : TxCert (b.sPreCpi hCpi) sFeeIn (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hCap : (PortfolioHeader.read sFeeIn (b.dataPtr 2)).capital = cap)
    (hLock : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) idx)).lockedMm = lock)
    (hMP : TypedLiqMeta.MPq (b.sPreCpi hCpi) sFeeIn) (hLe : liqFee.toNat ≤ cap.toNat + lock.toNat)
    (hVM : checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi))
    (hFeeBlk : liqFeeBlock (b.dataPtr 0) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) idx) cap lock liqFee
      (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (AccountView.keyPtr (b.slotPtr 0))
      sFeeIn = .ok () sFee) :
    ∀ j : Fin 7, j = 3 ∨ j = 5 →
      (b.acct j).owner ≠ splTokenProgId → (b.acct j).owner ≠ splToken2022ProgId →
      ∀ x, (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
          inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) →
        sFee.mem x = b.sPre.mem x := by
  have prefixFrame : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]) :=
    cert.1.weaken fun _ => pflFoot_inDirty b hnd P
  have preKeep {t : SvmState} (fr : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 2]))
      (j : Fin 7) (ch : j = 3 ∨ j = 5) {x : Ptr}
      (hx : inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
        inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) :
      t.mem x = b.sPre.mem x := by
    have hHi := (b.slot_info (hnd j)).2.1
    change (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + _ < 2 ^ 64 at hHi
    have hLt (c : UInt64) (hc : c.toNat ≤ 88) : (b.slotPtr j.val + c).toNat = (b.slotPtr j.val).toNat + c.toNat :=
      u64_add_toNat_noWrap (by omega)
    have h40 := hLt 40 (by decide)
    have h80 := hLt 80 (by decide)
    have hSp : inSpanNat (b.slotPtr j.val) (88 + (b.acct j).data.size) x := by
      change inSpan (b.slotPtr j.val + 40) 32 x ∨ inSpanNat (b.slotPtr j.val + 80) _ x at hx
      unfold inSpan inSpanNat at hx
      unfold inSpanNat
      simp only [UInt64.reduceToNat] at hx h40 h80
      omega
    exact mem_clean (ds1 := []) (fr.weaken fun _ => Or.inl ∘ Or.inl ∘ dirty_lift)
      (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j)) nofun
      (Or.inl (ch.elim (· ▸ by decide) (· ▸ by decide))) (Nat.le_refl _) hSp
  rcases liqFeeBlock_readback pf hi _ _ liqFee _ _ _ _ _ hCap hLock hLe hFeeBlk with
    ⟨_, rfl⟩ | ⟨_, sD, _, _, ctxD, _, _, _, _, _, _, _, _, rt, hspD, hCPI⟩
  · exact fun j ch _ _ _ hx => preKeep prefixFrame j ch hx
  · have frD : MemStackOr b.sPre sD (dirtyData b ([0, 1, 2] : List (Fin 7))) :=
      prefixFrame.trans_same ((ctxD.w.weaken fun _ h => wall_pflFoot pf hi h).weaken
        fun _ => pflFoot_inDirty b hnd P)
    obtain ⟨hTok, _, _⟩ := TypedVaultWire.checkDexVaultAndMint_tok_vault b hnd hVM
    have seed := FrameAuto.slot_subspan (b := b) (i := 0) (off := ABI.accKeyOffset) (w := 32) (hnd 0)
      (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))
    have hb := (room.of_sp_eq hspD).mono (by decide : 449 ≤ 904)
    have hCpiD : sD.cpiHandler = hCpi := rt.1.trans hMP.1
    have hCalD : sD.callerProgramId = pubkeyToBytes w.progId :=
      rt.2.trans (hMP.2.trans (serializeTx_resets_runtime c metas signers ix w.progId).2.2.2.2)
    have pol : CpiPolicyAgave (bytesToPubkey sD.callerProgramId) sD.cpiHandler := by
      rwa [hCalD, bytesToPubkey_pubkeyToBytes, hCpiD]
    have hdr (i : Fin 7) := b.slot_hdr_info_of_unchanged (hnd i)
      (b.hdr_unchanged_of_inDirtyDataSlots frD (hnd i))
    rcases hTok with hTok | hTok22
    · let slots : TransferSlots b := ⟨6, 5, 4, 3, 5, hnd 6, hnd 5, hnd 4, hnd 3, hnd 5, by decide, hTok⟩
      have ctx := TransferContext.of_bundle slots frD
      obtain ⟨out, _, _, _, _⟩ := spl_transfer_checked_signed_postgen_spec pol hb
        (TransferGeometry.of_context ctx).1 (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1)
        (FrameAuto.slot_spanValid seed (hnd 0)).2 (fun _ => ctx.disjoint) hCPI
      intro j ch hNeSpl _ _ _
      obtain ⟨_, _, hOwn5, hOwn3, _⟩ := out.pre
      rcases ch with rfl | rfl
      · exact False.elim (hNeSpl ((hdr 3).2.1.symm.trans hOwn3))
      · exact False.elim (hNeSpl ((hdr 5).2.1.symm.trans hOwn5))
    · obtain ⟨_, _, _, _, keep, _, _⟩ := AbstractToken2022VaultCpi.tokenTransferCheckedSigned_tok22_frame
        b hnd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide) (by decide) (by decide)
        (Or.inl rfl) hPol w.hProgNe2022 frD hCpiD hCalD (rt.3.trans hMP.3) hb.1 hb.2
        (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
        ((hdr 6).1.trans hTok22) hCPI
      exact fun j ch _ hNe22 x hx => (keep j ((hdr j).2.1 ▸ hNe22) x hx).trans (preKeep frD j ch hx)

#print axioms mode1Rest_keeper_owner_matcher_im
#print axioms feeBlock_foreign_keep

end Percolator.Verify.AbstractVaultLpMode1Pres

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpMode1Pres."
