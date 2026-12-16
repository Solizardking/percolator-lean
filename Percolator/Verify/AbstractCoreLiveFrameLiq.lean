import Percolator.Verify.AbstractCoreLiveFrameVault
import Percolator.Verify.TypedCoreMarketIdLiq
import Percolator.Verify.AbstractLiqFeeCpi

/-!
Account-data framing for initialized foreign accounts and `Market.marketId` preservation on live
markets for `handleLiquidate` (Core LiveOp `.liquidate`, across both liquidation modes and all
fee-transfer branches: zero fee, SPL Token v1, and Token-2022).
-/
namespace Percolator.Verify.AbstractCoreLiveFrameLiq
open LeanSVM LeanSVM.Verify LeanSVM.Verify.AgaveAuto LeanSVM.Verify.MathSpecs Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps Percolator.Verify.AbstractToken2022VaultCpi Percolator.Verify.AbstractTradeWire1
open Percolator.Verify.AbstractKernelInvPfl Percolator.Verify.TypedLiqPhases Percolator.Verify.AbstractLiqMode1Base
open Percolator.Verify.TypedLiqId Percolator.Verify.TypedLiqEnv4 Percolator.Verify.AbstractTradeWire2
open Percolator.Verify.TypedCoreMarketIdKernels Percolator.Verify.TypedCoreMarketIdLiq
open Percolator.Verify.AbstractCoreLiveFrameVault
private theorem lt3 : ∀ j ∈ [0, 1, 2], j < 3 := by decide
/-- `handleLiquidate` preserves initialized foreign accounts and every live market's `marketId`. -/
theorem liquidate_coreOpFrames {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    (hRun : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    CoreOpFrames pid c (commitTx c metas sg post) := by
  have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas sg ix pid hCpi (k := 2048) (by omega)
  obtain ⟨_, _, _, _, _, _, _, _, _, mode, side, n, _, _, slotIdx, curSlot, _, _, _, sIn, sSettle,
      _, hP⟩ := liq_prefix_state hSp0
    (fun _ _ _ _ _ _ _ _ _ hu hc hm hp => (liquidation_accounts hB hCpi hu hc hm hp).choose_spec.choose_spec.1) hRun
  obtain ⟨hU, hN, hDMP, hMD, hPD, hVM, _, _, hi, _, _, _, hIn, hLoc, hSettle, hFr, hStAll, -,
    liqFee, sFeeIn, sFee, hSt, hMP, hLe, _, hFeeBlk, hTail⟩ := hP
  obtain ⟨b, P, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts hB hCpi hU hDMP hMD hPD
  have hSpIn : StackRoom sIn 56 := StackStep.room_after (need := 56) (k := 40) (hSp0.mono (by omega)) hIn.2
  have hA := (findLegLoop_spec (h := hLoc)).2.elim (·.2.2.1.1) fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨c2, -, -⟩ := o13_settle_cert pf hi hSpIn hA hSettle
  have hMem : MemStackOr sSettle sFeeIn (fun _ => False) := MemStackOr.trans_same hFr.1 hSt.2.1
  obtain ⟨hHdr, hLeg⟩ := pfl_read_frame pf hMem (fun _ _ h => h)
  have cert := ((o13_stack_cert pf hIn.1).trans c2).trans (o13_stack_cert pf hMem)
  have room : StackRoom sFeeIn (448 + 456) :=
    StackStep.room_after (k := 336 + 56) (hSp0.mono (by omega)) (hStAll.trans hSt.1)
  have hCap := congrArg PortfolioHeader.capital hHdr
  have hLock := congrArg Leg.lockedMm (hLeg slotIdx hi)
  have preF := cert.1.weaken fun _ => pflFoot_inDirty b hnd P
  have out := AbstractLiqFeeCpi.liqFeeBlock_dmp_preserve b P pf hnd hPol hNe22 hVM hi hCap hLock hLe preF hMP
    room hFeeBlk
  have midFee : KeepsMid (b.dataPtr 1) (b.sPreCpi hCpi) sFee :=
    (liq_prefix_mid pf hi hSpIn hIn.1 hSettle hMem).trans (congrArg Market.marketId out.mktEq)
  have keepSpl {sPost : SvmState} {ds : List Nat} (tail : MemStackOr sFee sPost (DirtyData b ds))
      (ds37 : ∀ j ∈ ds, j < 3 ∨ j = 7) (j : Nat) (hj : j < metas.length) (mem : j ∈ [5, 3]) (a : ChainAcct)
      (ha : c.accts (metas[j]'hj).key = some a) (hN22 : a.owner ≠ splToken2022ProgId)
      (hNSpl : a.owner ≠ splTokenProgId ∨ a.data.size ≠ 165) :
      ∃ a', (commitTx c metas sg sPost).accts (metas[j]'hj).key = some a' ∧ a'.owner = a.owner ∧
        a'.data = a.data := by
    have hii : j = 5 ∨ j = 3 := by simpa using mem
    obtain ⟨i, rfl⟩ : ∃ i : Fin 7, i.val = j := ⟨⟨j, by omega⟩, rfl⟩
    have fin {sD : SvmState} (fr : MemStackOr b.sPre sD (b.inDirtyDataSlots [0, 1, 2]))
        (keep : ∀ x, (inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x ∨
          inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x) →
          sFee.mem x = sD.mem x) :
        ∃ a', (commitTx c metas sg sPost).accts (b.key i) = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data :=
      (TypedVaultWire.commit_slot_unchanged_of_mem b (hnd i) fun x hx =>
        have hSub := TypedVaultWire.span_owner_or_data_sub_slot b (hnd i) hx
        (mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl) hj (b.hNonDup i (hnd i)) nofun
          (Or.inl fun h => absurd (ds37 i.val h) (by omega)) (Nat.le_refl _) hSub).trans ((keep x hx).trans
          (mem_clean (ds1 := []) (fr.weaken fun _ => Or.inl ∘ Or.inl ∘ dirty_lift) hj (b.hNonDup i (hnd i)) nofun
            (Or.inl fun h => absurd (lt3 _ h) (by omega)) (Nat.le_refl _) hSub))).1 a ha
    rcases liqFeeBlock_readback pf hi _ _ liqFee _ _ _ _ _ hCap hLock hLe hFeeBlk with
      ⟨-, rfl⟩ | ⟨_, sD, _, _, ctxD, _, _, _, _, _, _, _, _, rt, hspD, hCPI⟩
    · exact fin preF fun _ _ => rfl
    · have fr := preF.trans_same ((ctxD.w.weaken fun _ h => wall_pflFoot pf hi h).weaken
        fun _ => pflFoot_inDirty b hnd P)
      obtain ⟨hTok, -, -⟩ := TypedVaultWire.checkDexVaultAndMint_tok_vault b hnd hVM
      have frD : MemStackOr b.sPre sD (TxCommitFrame.dirtyData b ([0, 1, 2] : List (Fin 7))) := fr
      have seed := FrameAuto.slot_subspan (b := b) (i := 0) (off := ABI.accKeyOffset) (w := 32) (hnd 0)
        (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))
      have hb := (room.of_sp_eq hspD).mono (by decide : 449 ≤ 448 + 456)
      have hCallerD : sD.callerProgramId = pubkeyToBytes pid :=
        rt.2.trans (hMP.2.trans (serializeTx_resets_runtime c metas sg ix pid).2.2.2.2)
      have hdr (i : Fin 7) := b.slot_hdr_info_of_unchanged (hnd i)
        (b.hdr_unchanged_of_inDirtyDataSlots fr (hnd i))
      have e := acctOrEmpty_eq_of_lookup ha
      rcases hTok with hTok | hTok22
      · let slots : TxCommitFrame.TransferSlots b :=
          ⟨6, 5, 4, 3, 5, hnd 6, hnd 5, hnd 4, hnd 3, hnd 5, by decide, hTok⟩
        have ctx := TransferContext.of_bundle slots frD
        have hPolD : CpiPolicyAgave (bytesToPubkey sD.callerProgramId) sD.cpiHandler := by
          rwa [hCallerD, bytesToPubkey_pubkeyToBytes, rt.1.trans hMP.1]
        obtain ⟨xfer, -⟩ := SplTransferAuto.spl_transfer_checked_signed_postgen_spec
          hPolD hb (SplTransferAuto.TransferGeometry.of_context ctx).1
          (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
          (fun _ => ctx.disjoint) hCPI
        obtain ⟨-, -, ownsSrc, ownsDst, lenSrc, lenDst, -⟩ := xfer.pre
        have z5 := (readAccDataLen_of_dataFrame frD (hnd 5)).symm.trans (congrArg UInt64.toNat lenSrc)
        have z3 := (readAccDataLen_of_dataFrame frD (hnd 3)).symm.trans (congrArg UInt64.toNat lenDst)
        rcases hii.imp (Fin.ext (b := 5)) (Fin.ext (b := 3)) with rfl | rfl
        · exact hNSpl.elim (absurd (e ▸ (hdr 5).2.1.symm.trans ownsSrc)) (absurd (e ▸ z5))
        · exact hNSpl.elim (absurd (e ▸ (hdr 3).2.1.symm.trans ownsDst)) (absurd (e ▸ z3))
      · obtain ⟨-, -, -, -, hKeep, -⟩ := tokenTransferCheckedSigned_tok22_frame
          b hnd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide) (by decide) (by decide) (Or.inl rfl)
          hPol hNe22 frD (rt.1.trans hMP.1) hCallerD (rt.3.trans hMP.3) hb.1 hb.2
          (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
          ((hdr 6).1.trans hTok22) hCPI
        exact fin fr (hKeep i fun he => hN22 (e ▸ (hdr i).2.1.symm.trans he))
  have finish {ex : List Nat} (exPfl : ∀ j ∈ ex, j = 7 ∧ ∃ (hj : j < metas.length) (oQ : ChainAcct),
      c.accts (metas[j]'hj).key = some oQ ∧ oQ.owner = pid ∧ oQ.data.size = portfolioLayout.totalSize.toNat)
      (tailMem : MemStackOr sFee post (DirtyData b ([0, 1, 2] ++ ex)))
      (midTail : KeepsMid (b.dataPtr 1) sFee post) : CoreOpFrames pid c (commitTx c metas sg post) := by
    have hL := b.hLen
    let D (k : Pubkey) : Prop :=
      ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ex ++ [5, 3] ∧ (metas[j]'hj).key = k
    have avoidD : SlotsAvoid c metas sg D
        (fun x => (DirtyData b ([0, 1, 2] ++ ex) x ∨ b.inDirtySlots [5, 3] x) ∨ x.toNat < ACC_MEM_LO.toNat) :=
      fun j hj ndj clean x hx => slot_avoid b hj ndj
        (fun h => clean ⟨_, by omega, List.mem_append_right _ h, rfl⟩)
        (inSlotHeaderOrData_sub_inSlotFull (serializeTx_slot_info c metas sg ix pid b.hB hj ndj).2.1 hx)
        (Or.inl fun h => clean ⟨j, hj, List.mem_append_left _ h, rfl⟩)
    have foot := (out.feeFoot.trans tailMem).weaken fun _ h => h.elim (Or.imp_left
      (Or.imp_left fun ⟨j, hj, m, n, s⟩ => ⟨j, hj, List.mem_append_left _ m, n, s⟩)) (Or.inl ∘ Or.inl)
    have ac := TypedSimpleWire.accountFrame_of_avoid (p := pid) b.hB foot avoidD
    have ds37 : ∀ j ∈ ([0, 1, 2] ++ ex), j < 3 ∨ j = 7 := fun j h =>
      (List.mem_append.mp h).elim (.inl ∘ lt3 j) fun e => .inr (exPfl j e).1
    have keepOther (k : Pubkey) (a : ChainAcct) (ha : c.accts k = some a) (hN22 : a.owner ≠ splToken2022ProgId)
        (hNSpl : a.owner ≠ splTokenProgId ∨ a.data.size ≠ 165)
        (hNP : a.owner ≠ pid ∨ (a.data.size ≠ Dex.size.toNat ∧ a.data.size ≠ PflOff.size.toNat ∧
          a.data.size ≠ portfolioLayout.totalSize.toNat)) (hN1 : k ≠ b.key 1) :
        ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data := by
      by_cases hD : D k
      · obtain ⟨j, hj, mem, rfl⟩ := hD
        rcases List.mem_append.mp mem with mem1 | memS
        · rcases List.mem_append.mp mem1 with mem012 | memEx
          · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by simpa using mem012
            · have hEq := Option.some.inj (ha.symm.trans P.hD)
              exact hNP.elim (fun h => absurd (hEq ▸ P.ownD) h) (fun h => absurd (hEq ▸ P.szD) h.1)
            · exact absurd rfl hN1
            · have hEq := Option.some.inj (ha.symm.trans P.hP)
              exact hNP.elim (fun h => absurd (hEq ▸ P.ownP) h) (fun h => absurd (hEq ▸ P.szP) h.2.1)
          · obtain ⟨-, _, oQ, hQ, oOw, oSz⟩ := exPfl j memEx
            have hEq := Option.some.inj (ha.symm.trans hQ)
            exact hNP.elim (fun h => absurd (hEq ▸ oOw) h) (fun h => absurd (hEq ▸ oSz) h.2.2)
        · exact keepSpl tailMem ds37 j hj memS a ha hN22 hNSpl
      · exact ac.present k a hD ha
    refine ⟨fun k a ha ho hNSpl hN22 _ _ =>
        keepOther k a ha hN22 (Or.inl hNSpl) (Or.inl ho)
          (fun e => ho ((congrArg ChainAcct.owner (Option.some.inj ((e ▸ ha).symm.trans P.hM))).trans P.ownM)),
      fun k m1 m2 h1 h2 l1 _ => ?_⟩
    by_cases e1 : k = b.key 1
    · subst e1
      have rb := (TxCommitFrame.readback_of_header (b := b) (i := 1) ⟨hnd 1, P.wM⟩ fun x hx =>
        (mem_clean foot (by omega) (b.hNonDup 1 (hnd 1)) (by decide) (Or.inr rfl) (Nat.le_add_right _ _) hx).symm).1
      have rd2 : Market.readBytes m2.data = Market.read post (b.dataPtr 1) :=
        acctOrEmpty_eq_of_lookup h2 ▸ rb.readStruct (svm_codec Market) (size_le P.hM P.szM)
      change (Market.readBytes m2.data).marketId = (Market.readBytes m1.data).marketId
      rw [rd2, midFee.trans midTail, Option.some.inj (h1.symm.trans P.hM), P.rdM]
      exact congrArg Market.marketId (dmp_mkt_mem (b.sPreCpi_mem hCpi) (b.dataPtr 1))
    · obtain ⟨a', ha', -, hda⟩ := keepOther k m1 h1 (l1.1 ▸ hNe22) (Or.inr (l1.2.1 ▸ by decide))
        (Or.inr ⟨l1.2.1 ▸ by decide, l1.2.1 ▸ by decide, l1.2.1 ▸ by decide⟩) e1
      cases Option.some.inj (h2.symm.trans ha')
      exact mid_eq_of_data hda
  by_cases hm1 : mode = 1
  · subst hm1
    obtain ⟨hn9, lq, lo, hlq, _, hG, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ hTail
    obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB hCpi b hnd
      (AbstractLiqFeeCpi.agree6_of_feeFoot hnd (by decide) out.feeFoot) (b.slot_hdr_info_of_unchanged (hnd 0) fun _ hx =>
        (mem_clean out.feeFoot (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 0 (hnd 0)) (by decide)
          (Or.inr rfl) (Nat.le_add_right _ _) hx).symm).1 hN hn9 pf
      (size_le P.hD P.szD) (size_le P.hM P.szM) (size_le P.hP P.szP) hlq hG
    obtain ⟨oQ, eQ, typed, -, -⟩ := ts.account
    obtain ⟨hU2, -⟩ := mode1_rest pf hi ts.frame out.roomFee rest
    have victim {x : Ptr} (h : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :
        DirtyData b [0, 1, 2, 7] x :=
      let ⟨j, hj, mem, nj, lo, hi⟩ := dirty_lift (pflFoot_inDirty b hnd P h)
      ⟨j, hj, List.mem_append_left [7] mem, nj, lo, hi⟩
    have tMem : MemStackOr sFee post (DirtyData b ([0, 1, 2] ++ [7])) :=
      hU2.2.2.2.weaken fun x hx => hx.elim victim fun h => h.elim (victim ∘ .inl) fun h =>
        h.elim (victim ∘ .inr ∘ .inl) (span7_dirty b8 ts.canonical
          (acctOrEmpty_eq_of_lookup eQ ▸ (portfolioLayout_totalSize ▸ typed.2.1)))
    exact finish
      (fun _ mem => List.mem_singleton.mp mem ▸ ⟨rfl, _, oQ, eQ, typed.1, typed.2.1⟩) tMem
      (mode1Rest_mid pf hi ts.frame out.roomFee rest)
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ slotIdx hm1] at hTail
    obtain ⟨-, -, tMem, -, -⟩ := mode0_id_frame_gsum pf hi side _ curSlot (out.roomFee.mono (by omega)) hTail
    exact finish (ex := []) nofun
      (tMem.weaken fun _ h => dirty_lift (pflFoot_inDirty b hnd P h))
      (mode0Phase_mid pf hi side _ curSlot (out.roomFee.mono (by omega)) hTail)
end Percolator.Verify.AbstractCoreLiveFrameLiq
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreLiveFrameLiq."
