/-
  Percolator.Verify.AbstractCoreLiqBridge
  Commit-level readback for compiled `handleLiquidate` (Op 12), connecting
  `AbstractCoreLiqFee` + `AbstractTradeWire2` / `AbstractLiqMode1Base` / `TypedLiqEnv4` to `AbsRel`.
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCoreHelpers
import Percolator.Verify.AbstractCoreTradeBridge
import Percolator.Verify.AbstractCoreLiqFee
import Percolator.Verify.AbstractBufferShortfallKernels
import Percolator.Verify.AbstractResolveDebtLiqPrefix
import Percolator.Verify.TypedLiqCrossState
import Percolator.Verify.AbstractPortfolioSumsKernels
import LeanSVM.Verify.Hygiene
namespace Percolator.Verify.AbstractCoreLiqBridge
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.AgaveAuto Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractTradeWire1
open Percolator.Verify.AbstractTradeWire2 Percolator.Verify.TypedLiqPhases
open Percolator.Verify.AbstractLiqMode1Base Percolator.Verify.TypedLiqId Percolator.Verify.TypedLiqEnv4
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCoreTradeBridge Percolator.Verify.AbstractCoreLiqFee
open Percolator.Verify.AbstractBufferShortfallKernels Percolator.Verify.AbstractResolveDebtLiqPrefix
open Percolator.Verify.TypedLiqCrossState
private theorem mem_012_lt3 {j : Nat} (h : j ∈ ([0, 1, 2] : List Nat)) : j < 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega
private theorem liq_settle_bd {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {cur sf : UInt64} {mode : UInt8} {s0 sIn sSettle sFeeIn sFee post : SvmState}
    {M : Market} {H : PortfolioHeader} {L : Leg}
    (hSpIn : StackRoom sIn 56) (hIn : MemStackOr s0 sIn (fun _ => False))
    (hSettle : settleAndRefreshLeg d m p i cur (mode == 0) sIn = .ok sf sSettle)
    (hMem : MemStackOr sSettle sFeeIn (fun _ => False))
    (hFeeEq : Market.read sFee m = Market.read sFeeIn m)
    (hTail : (Market.read post m).buffer = (Market.read sFee m).buffer ∧
      (Market.read post m).cumBadDebtPaid = (Market.read sFee m).cumBadDebtPaid)
    (hM0 : Market.read s0 m = M) (hH0 : PortfolioHeader.read s0 p = H)
    (hL0 : Leg.read s0 (legPtrAt p i) = L) :
    (mode = 1 → sf = 0) ∧ SettlementExact M H L sf ∧ ChargeEffect M (Market.read post m) sf := by
  obtain ⟨hEff, hExact⟩ := compiled_settle_charge_effect pf hi cur (mode == 0) rfl rfl rfl rfl hSpIn hSettle
  have hMIn := (Market.read_eq_of_memStackOr pf.vm hIn (fun _ _ h => h)).trans hM0
  have hHIn := (PortfolioHeader.read_eq_of_memStackOr (pf.leg hi).vp hIn (fun _ _ h => h)).trans hH0
  have hLIn := (Leg.read_eq_of_memStackOr (pf.leg hi).vl hIn (fun _ _ h => h)).trans hL0
  have hMFeeIn := Market.read_eq_of_memStackOr pf.vm hMem (fun _ _ h => h)
  refine ⟨fun hm1 => ?_, by rwa [hMIn, hHIn, hLIn] at hExact,
    by rw [hTail.1, hFeeEq, hMFeeIn, hEff.1, hMIn],
    by rw [hTail.2, hFeeEq, hMFeeIn, hEff.2, hMIn]⟩
  subst hm1
  exact (nonbankrupt_settle_never_charges_buffer pf hi cur rfl rfl rfl rfl hSpIn hSettle).1
/-- Commit-level effect of `handleLiquidate` (Op 12) connecting compiled execution to `AbsRel`
    with both-sides SPL transfer constraints (`vaultBal' = vaultBal - fee`, `liqBal' = liqBal + fee`). -/
theorem liq_commit_effect {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (hR : AbsRel progId c w)
    (hVaultSpl : ∀ d, w.dex (metaKeyOrZero metas 0) = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ (dexKey mktKey vicKey vaultKey : Pubkey) (fee : UInt64)
      (d d' : Dex) (m m' : Market) (pV pV' : PortfolioState)
      (pfls' : Pubkey → Option PortfolioState) (spl' : Pubkey → Option Nat),
      AbsRel progId (commitTx c metas signers post) { w with
        dex := mapUpdate w.dex dexKey d', markets := mapUpdate w.markets mktKey m'
        portfolios := pfls', splBalances := spl' } ∧
      w.dex dexKey = some d ∧ w.markets mktKey = some m ∧ w.portfolios vicKey = some pV ∧
      m.dex = dexKey ∧ pV.hdr.dex = dexKey ∧ d.vaultPda = vaultKey ∧
      (MktGlobalInv m → DexBucketsConserved d →
        MktGlobalInv m' ∧ DexBucketsConserved d' ∧ mktFrozenFields m' = mktFrozenFields m ∧
        d'.quoteMint = d.quoteMint ∧ d'.vaultPda = d.vaultPda ∧
        d'.vaultBalance.toNat + fee.toNat = d.vaultBalance.toNat) ∧
      m'.dex = m.dex ∧ pV'.hdr.dex = pV.hdr.dex ∧
      ((pfls' = mapUpdate w.portfolios vicKey pV' ∧
          pV'.hdr.capital.toNat + pV'.hdr.totalLockedMm.toNat + d.totalCapital.toNat =
            pV.hdr.capital.toNat + pV.hdr.totalLockedMm.toNat + d'.totalCapital.toNat) ∨
        ∃ kQ pQ pQ', kQ ≠ vicKey ∧ w.portfolios kQ = some pQ ∧ pQ.hdr.dex = dexKey ∧
          pQ'.hdr.dex = pQ.hdr.dex ∧ pfls' = mapUpdate (mapUpdate w.portfolios vicKey pV') kQ pQ' ∧
          pV'.hdr.capital.toNat + pV'.hdr.totalLockedMm.toNat +
            pQ'.hdr.capital.toNat + pQ'.hdr.totalLockedMm.toNat + d.totalCapital.toNat =
            pV.hdr.capital.toNat + pV.hdr.totalLockedMm.toNat +
            pQ.hdr.capital.toNat + pQ.hdr.totalLockedMm.toNat + d'.totalCapital.toNat) ∧
      ((fee = 0 ∧ spl' = w.splBalances) ∨
        (0 < fee.toNat ∧
          ∃ liqTokKey vBal lBal, liqTokKey ≠ vaultKey ∧ w.splBalances vaultKey = some vBal ∧
            (∀ s, w.splBalances liqTokKey = some s → s = lBal) ∧
            fee.toNat ≤ vBal ∧ lBal + fee.toNat < 2 ^ 64 ∧
            spl' = mapUpdate (mapUpdate w.splBalances vaultKey (vBal - fee.toNat))
              liqTokKey (lBal + fee.toNat))) ∧
      (∃ (legIdx : Fin 8) (sf : UInt64),
        (decide (liqIxMode ix = 1) = true → sf = 0) ∧
        (pV.legs legIdx).marketId = m.marketId ∧
        SettlementExact m pV.hdr (pV.legs legIdx) sf ∧ ChargeEffect m m' sf) ∧
      mktKey = metaKeyOrZero metas 1 ∧ vicKey = metaKeyOrZero metas 2 ∧ dexKey = metaKeyOrZero metas 0 ∧
      (∀ k vA, c.accts k = some vA → vA.isInitSplTokenV1 → k ≠ vaultKey →
        AcctUntouched c (commitTx c metas signers post) k ∨
        (∃ vA', (commitTx c metas signers post).accts k = some vA' ∧ vA'.isInitSplTokenV1 ∧
          vA'.splMint = vA.splMint ∧ vA'.splOwner = vA.splOwner ∧
          vA'.splDelegateOpt = vA.splDelegateOpt ∧ vA.splAmount.toNat ≤ vA'.splAmount.toNat)) ∧
      (∀ k, AcctUntouched c (commitTx c metas signers post) k ∨
        ((∀ a, c.accts k = some a → a.owner = progId ∨ a.data.size = 165) ∧
          (∀ a, (commitTx c metas signers post).accts k = some a →
            a.owner = progId ∨ a.owner = splTokenProgId))) := by
  have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix progId hCpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
      curSlot, mid, shortfall, freshCtx, sIn, sSettle, sFresh, hP, hModeLd, hMidEq, -, -, -⟩ := liq_prefix_debt hSp0
    (fun _ _ _ _ _ _ _ _ _ hu hc hm hp => (liquidation_accounts hB hCpi hu hc hm hp).choose_spec.choose_spec.1) hRun
  obtain ⟨hU, hN, hDMP, hMD, hPD, hVM, _, _, hi, _, _, _, hIn, hLoc, hSettle, hFr, hStAll, -,
    liqFee, sFeeIn, sFee, hSt, hMP, hLe, _, hFeeBlk, hTail⟩ := hP
  have hModeEq : mode = liqIxMode ix := liq_mode_eq_ix hB hU hModeLd
  obtain ⟨b, accounts, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts hB hCpi hU hDMP hMD hPD
  have hSpIn : StackRoom sIn 56 := StackStep.room_after (need := 56) (k := 40) (hSp0.mono (by omega)) hIn.2
  have hA := (findLegLoop_spec (h := hLoc)).2.elim (·.2.2.1.1) fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨c2, -, _⟩ := o13_settle_cert pf hi hSpIn hA hSettle
  have hMem : MemStackOr sSettle sFeeIn (fun _ => False) := MemStackOr.trans_same hFr.1 hSt.2.1
  obtain ⟨hHdr, hLeg⟩ := pfl_read_frame pf hMem (fun _ _ h => h)
  have cert := ((o13_stack_cert pf hIn.1).trans c2).trans (o13_stack_cert pf hMem)
  have room : StackRoom sFeeIn (448 + 456) :=
    StackStep.room_after (k := 336 + 56) (hSp0.mono (by omega)) (hStAll.trans hSt.1)
  obtain ⟨_, hOwn5, hVltOff⟩ := TypedVaultWire.checkDexVaultAndMint_tok_vault b hnd hVM
  have hDexW : w.dex (b.key 0) = some (dexOf accounts.oD) :=
    (hR.dexRel _ _).mpr ⟨accounts.oD, accounts.hD, ⟨accounts.ownD, accounts.szD, accounts.magD⟩, rfl⟩
  have hVKey : b.key 5 = (dexOf accounts.oD).vaultPda :=
    hVltOff.symm.trans (congrArg Dex.vaultPda ((dmp_dex_mem (serializeTxWithCpi_mem c metas signers ix
      progId hCpi) (b.dataPtr 0)).trans accounts.rdD.symm))
  obtain ⟨vBal, hvBal⟩ := hVaultSpl _ ((metaKeyOrZero_eq_bundle_key b 0).symm ▸ hDexW)
  rw [← hVKey] at hvBal
  obtain ⟨vA, hvLk, hvSpl, hvAmt⟩ := (hR.splRel _ _).mp hvBal
  have hEqV : b.acct 5 = vA := acctOrEmpty_eq_of_lookup hvLk
  obtain ⟨dsS, spl', FI⟩ := liq_fee_extract hR accounts pf hnd hPol hi room cert
    (congrArg PortfolioHeader.capital hHdr) (congrArg Leg.lockedMm (hLeg slotIdx hi)) hMP hLe
    (hOwn5.symm.trans (hEqV ▸ hvSpl.1)) hvBal (hEqV ▸ hvAmt) hFeeBlk
  have hCredPre : CreditDelta (b.sPreCpi hCpi) sFee (b.dataPtr 0) (b.dataPtr 2) := by
    have h1 := (pfl_read_frame pf hIn.1 (fun _ _ bad => bad)).1
    have h2 := Dex.read_eq_of_memStackOr pf.vd hIn.1 (fun _ _ bad => bad)
    have h3 := AbstractPortfolioSumsT2.settleAndRefreshLeg_credit pf hi hSpIn hSettle
    have h4 := Dex.read_eq_of_memStackOr pf.vd hMem (fun _ _ bad => bad)
    have h5 := FI.credit
    dsimp only [TxSlotBundle.dataPtr, TxSlotBundle.sPreCpi] at h1 h2 h3 h4 h5 hHdr ⊢
    unfold CreditDelta
    rw [h1, h2, ← hHdr, ← h4] at h3
    omega
  let pVPost : PortfolioState :=
    ⟨PortfolioHeader.read post (b.dataPtr 2), fun j => Leg.read post (legPtrAt (b.dataPtr 2) (UInt64.ofNat j.val))⟩
  let postDb := commitTx c metas signers post
  have hPost : ∃ (ex : List Nat) (kLiqPfl : Option Pubkey) (pfls' : Pubkey → Option PortfolioState),
      MemStackOr sFee post (DirtyData b ([0, 1, 2] ++ ex)) ∧ (∀ j ∈ ex, j = 7) ∧
      DMId (b.sPreCpi hCpi) post (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) ∧
      ((Market.read post (b.dataPtr 1)).buffer = (Market.read sFee (b.dataPtr 1)).buffer ∧
        (Market.read post (b.dataPtr 1)).cumBadDebtPaid = (Market.read sFee (b.dataPtr 1)).cumBadDebtPaid) ∧
      (MktGlobalInv (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)) →
        DexBucketsConserved (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)) →
        MktGlobalInv (Market.read post (b.dataPtr 1)) ∧ DexBucketsConserved (Dex.read post (b.dataPtr 0)) ∧
        mktFrozenFields (Market.read post (b.dataPtr 1)) =
          mktFrozenFields (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)) ∧
        (Dex.read post (b.dataPtr 0)).quoteMint = (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)).quoteMint ∧
        (Dex.read post (b.dataPtr 0)).vaultPda = (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)).vaultPda ∧
        (Dex.read post (b.dataPtr 0)).vaultBalance.toNat + liqFee.toNat =
          (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)).vaultBalance.toNat) ∧
      (match kLiqPfl with
       | none => ex = [] ∧ pfls' = mapUpdate w.portfolios (b.key 2) pVPost ∧
           CreditDelta sFee post (b.dataPtr 0) (b.dataPtr 2)
       | some kQ => ∃ (b8 : TxSlotBundle c metas signers ix progId 8) (aQ aQ' : ChainAcct),
           ex = [7] ∧ kQ = b8.key 7 ∧ b8.nonDup 7 = true ∧ metaIsWritable metas (b8.key 7) = true ∧
           kQ ≠ b.key 2 ∧
           c.accts kQ = some aQ ∧ IsPflAcct progId aQ ∧ (pflOf aQ).dex = b.key 0 ∧
           postDb.accts kQ = some aQ' ∧ IsPflAcct progId aQ' ∧ (pflOf aQ').dex = (pflOf aQ).dex ∧
           pfls' = mapUpdate (mapUpdate w.portfolios (b.key 2) pVPost) kQ ⟨pflOf aQ', fun j => legOf aQ' j.val⟩ ∧
           (PortfolioHeader.read post (b.dataPtr 2)).capital.toNat +
             (PortfolioHeader.read post (b.dataPtr 2)).totalLockedMm.toNat +
             (pflOf aQ').capital.toNat + (pflOf aQ').totalLockedMm.toNat +
             (Dex.read sFee (b.dataPtr 0)).totalCapital.toNat =
             (PortfolioHeader.read sFee (b.dataPtr 2)).capital.toNat +
             (PortfolioHeader.read sFee (b.dataPtr 2)).totalLockedMm.toNat +
             (pflOf aQ).capital.toNat + (pflOf aQ).totalLockedMm.toNat +
             (Dex.read post (b.dataPtr 0)).totalCapital.toNat) := by
    by_cases hm1 : mode = 1
    · subst hm1
      obtain ⟨hn9, lq, lo, hlq, _, hG, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ hTail
      have hdr0 : AccMemUnchanged (b.sPreCpi hCpi) sFee (b.slotPtr 0) 88 := fun _ hx =>
        (mem_clean FI.foot (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 0 (hnd 0))
          (fun h => absurd (FI.hdsS 0 h) (by decide)) (Or.inr rfl) (by omega) hx).symm
      obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB hCpi b hnd (liq_fee_agree6 FI hnd)
        (b.slot_hdr_info_of_unchanged (hnd 0) hdr0).1 hN hn9 pf (size_le accounts.hD accounts.szD)
        (size_le accounts.hM accounts.szM) (size_le accounts.hP accounts.szP) hlq hG
      obtain ⟨oQ, eQ, typedQ, hdrQ, _⟩ := ts.account
      have zQ : (c.acctOrEmpty (metas[7]'(Nat.lt_of_lt_of_le (by decide) b8.hLen)).key).data.size = PflOff.size.toNat :=
        acctOrEmpty_eq_of_lookup eQ ▸ portfolioLayout_totalSize ▸ typedQ.2.1
      obtain ⟨hU2, hK2, -, -, -⟩ := mode1_rest pf hi ts.frame FI.room rest
      have victim {x : Ptr} (h : AbstractKernelInvPfl.PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :
          DirtyData b [0, 1, 2, 7] x :=
        let ⟨j, hj, mem, nj, lo, hi⟩ := dirty_lift (pflFoot_inDirty b hnd accounts h)
        ⟨j, hj, List.mem_append_left [7] mem, nj, lo, hi⟩
      have hTailMem : MemStackOr sFee post (DirtyData b ([0, 1, 2] ++ [7])) :=
        hU2.2.2.2.weaken fun x hx => hx.elim victim fun h => h.elim (victim ∘ .inl) fun h =>
          h.elim (victim ∘ .inr ∘ .inl) (span7_dirty b8 ts.canonical zQ)
      have hdr7 : AccMemUnchanged b8.sPre post (b8.slotPtr 7) 88 := fun _ hx =>
        (mem_clean ((FI.foot.trans hTailMem).weaken fun _ h => h.elim (Or.imp_left (Or.imp_left fun ⟨j, hj, m, n, s⟩ =>
          ⟨j, hj, List.mem_append_left _ m, n, s⟩)) (Or.inl ∘ Or.inl))
          (Nat.lt_of_lt_of_le (by decide) b8.hLen) (b8.hNonDup 7 ts.canonical)
          (fun h => absurd (FI.hdsS 7 h) (by decide)) (Or.inr rfl) (by omega) hx).symm
      have rQ := (TxCommitFrame.readback_of_header (b := b8) (i := 7) ⟨ts.canonical, ts.writable⟩ hdr7).1
      have rQH : pflOf ((commitTx c metas signers post).acctOrEmpty (b8.key 7)) =
          PortfolioHeader.read post (b8.dataPtr 7) :=
        rQ.readStruct (svm_codec PortfolioHeader)
          (Nat.le_trans (by decide) (size_le eQ (portfolioLayout_totalSize ▸ typedQ.2.1)))
      have hEqQ : b8.acct 7 = oQ := acctOrEmpty_eq_of_lookup eQ
      have hIsQ' : IsPflAcct progId ((commitTx c metas signers post).acctOrEmpty (b8.key 7)) :=
        ⟨rQ.owner_eq.trans ((congrArg ChainAcct.owner hEqQ).trans typedQ.1),
         rQ.data_size_eq.trans ((congrArg (·.data.size) hEqQ).trans typedQ.2.1),
         (congrArg PortfolioHeader.magic rQH).trans (hU2.2.1.2.2.2.1.trans
           ((congrArg PortfolioHeader.magic hdrQ.symm).trans typedQ.2.2))⟩
      have hNeQ : b8.key 7 ≠ b.key 2 := txAccSpecs_nonDup_key_ne c metas signers
        (Nat.lt_of_lt_of_le (by decide) b8.hLen) (Nat.lt_of_lt_of_le (by decide) b.hLen)
        (by decide : (7 : Nat) ≠ 2) (b8.hNonDup 7 ts.canonical) (b.hNonDup 2 (hnd 2))
      have hCred1 := AbstractPortfolioSumsT2.liq_mode1_phase_credit pf hi ts.frame FI.room rest
      refine ⟨[7], some (b8.key 7), _, hTailMem, fun _ h => List.mem_singleton.mp h, FI.id.trans hU2.1,
        mode1_badDebt pf hi ts.frame FI.room rest,
        fun mk dx => by
          obtain ⟨m1, c1, k1, q1, p1, vb1⟩ := FI.keeps mk dx
          obtain ⟨m2, c2, k2, q2, p2⟩ := hK2 m1 c1
          exact ⟨m2, c2, k2.trans k1, q2.trans q1, p2.trans p1,
            (congrArg (·.toNat + liqFee.toNat) hU2.2.2.1).trans vb1⟩,
        ⟨b8, oQ, _, rfl, rfl, ts.canonical, ts.writable, hNeQ, eQ, typedQ,
          (congrArg PortfolioHeader.dex hdrQ).trans ts.dex, rQ.lookup, hIsQ',
          (congrArg PortfolioHeader.dex rQH).trans
            (hU2.2.1.2.2.2.2.trans (congrArg PortfolioHeader.dex hdrQ.symm)), rfl, by
              dsimp only [TxSlotBundle.dataPtr] at hCred1 hdrQ rQH ⊢
              rw [hdrQ, rQH]
              omega⟩⟩
    · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ slotIdx hm1] at hTail
      obtain ⟨tId, tDex, tMem, _, _⟩ := mode0_id_frame_gsum pf hi side _ curSlot (FI.room.mono (by omega)) hTail
      have hCred0 := AbstractPortfolioSumsT2.liq_mode0_phase_credit pf hi side _ curSlot (FI.room.mono (by omega)) hTail
      refine ⟨[], none, _, tMem.weaken fun x h => dirty_lift (pflFoot_inDirty b hnd accounts h),
        nofun, FI.id.trans tId, mode0_badDebt pf hi side _ curSlot (FI.room.mono (by omega)) hTail,
        fun mk dx => by
          obtain ⟨m1, c1, k1, q1, p1, vb1⟩ := FI.keeps mk dx
          obtain ⟨m2, k2, _⟩ := mode0_conditional pf hi side _ curSlot (FI.room.mono (by omega)) hTail m1 c1
          exact ⟨m2, tDex ▸ c1, k2.trans k1, tDex ▸ q1, tDex ▸ p1,
            (congrArg (·.vaultBalance.toNat + liqFee.toNat) tDex).trans vb1⟩,
        rfl, rfl, by
          dsimp only [TxSlotBundle.dataPtr] at tDex hCred0 ⊢
          unfold CreditDelta
          rw [tDex]
          omega⟩
  obtain ⟨ex, kLiqPfl, pfls', hTailMem, hEx7, hIdAll, hTailBD, hKAll, hPflPost⟩ := hPost
  have hAllMem : MemStackOr (b.sPreCpi hCpi) post (fun x =>
      (DirtyData b ([0, 1, 2] ++ ex) x ∨ b.inDirtySlots dsS x) ∨ x.toNat < ACC_MEM_LO.toNat) :=
    (FI.foot.trans hTailMem).weaken fun _ h => h.elim (Or.imp_left (Or.imp_left fun ⟨j, hj, m, n, s⟩ =>
      ⟨j, hj, List.mem_append_left _ m, n, s⟩)) (Or.inl ∘ Or.inl)
  have hAvoid : SlotsAvoid c metas signers
      (fun k => ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ex ++ dsS ∧ (metas[j]'hj).key = k)
      (fun x => (DirtyData b ([0, 1, 2] ++ ex) x ∨ b.inDirtySlots dsS x) ∨ x.toNat < ACC_MEM_LO.toNat) :=
    fun j hj ndj clean x hx => slot_avoid b hj ndj (fun h => clean ⟨_, by omega, List.mem_append_right _ h, rfl⟩)
      (inSlotHeaderOrData_sub_inSlotFull (serializeTx_slot_info c metas signers ix progId b.hB hj ndj).2.1 hx)
      (Or.inl fun h => clean ⟨j, hj, List.mem_append_left _ h, rfl⟩)
  have hAc := accountFrame_of_avoid (pid := progId) (s := b.sPreCpi hCpi) b.hB rfl hAllMem hAvoid
  have hdrClean (i : Fin 3) : AccMemUnchanged b.sPre post (b.slotPtr i.val) 88 := fun _ hx =>
    (mem_clean hAllMem (Nat.lt_of_lt_of_le (Nat.lt_trans i.isLt (by decide)) b.hLen)
      (b.hNonDup ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ (hnd ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩))
      (fun h => by
        have := FI.hdsS i.val h
        omega) (Or.inr rfl) (by omega) hx).symm
  have r0 := (TxCommitFrame.readback_of_header (b := b) (i := 0) ⟨hnd 0, accounts.wD⟩ (hdrClean 0)).1
  have r1 := (TxCommitFrame.readback_of_header (b := b) (i := 1) ⟨hnd 1, accounts.wM⟩ (hdrClean 1)).1
  have r2 := (TxCommitFrame.readback_of_header (b := b) (i := 2) ⟨hnd 2, accounts.wP⟩ (hdrClean 2)).1
  have rD' : dexOf ((commitTx c metas signers post).acctOrEmpty (b.key 0)) = Dex.read post (b.dataPtr 0) :=
    r0.readStruct (svm_codec Dex) (size_le accounts.hD accounts.szD)
  have rM' : mktOf ((commitTx c metas signers post).acctOrEmpty (b.key 1)) = Market.read post (b.dataPtr 1) :=
    r1.readStruct (svm_codec Market) (size_le accounts.hM accounts.szM)
  obtain ⟨rP', rL'⟩ := r2.readArray portfolioLayout (size_le accounts.hP accounts.szP)
  have hMem0 := serializeTxWithCpi_mem c metas signers ix progId hCpi
  obtain ⟨hD0, hM0, hP0⟩ : Dex.read (b.sPreCpi hCpi) (b.dataPtr 0) = dexOf accounts.oD ∧
      Market.read (b.sPreCpi hCpi) (b.dataPtr 1) = mktOf accounts.oM ∧
      PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2) = pflOf accounts.oP :=
    ⟨(dmp_dex_mem hMem0 _).trans accounts.rdD.symm, (dmp_mkt_mem hMem0 _).trans accounts.rdM.symm,
     (dmp_hdr_mem hMem0 _).trans accounts.rdP.symm⟩
  obtain ⟨hEq0, hEq1, hEq2⟩ : b.acct 0 = accounts.oD ∧ b.acct 1 = accounts.oM ∧ b.acct 2 = accounts.oP :=
    ⟨acctOrEmpty_eq_of_lookup accounts.hD, acctOrEmpty_eq_of_lookup accounts.hM, acctOrEmpty_eq_of_lookup accounts.hP⟩
  have hIsD' : IsDexAcct progId (postDb.acctOrEmpty (b.key 0)) :=
    ⟨r0.owner_eq.trans ((congrArg ChainAcct.owner hEq0).trans accounts.ownD),
     r0.data_size_eq.trans ((congrArg (·.data.size) hEq0).trans accounts.szD),
     (congrArg Dex.magic rD').trans (hIdAll.1.trans ((congrArg Dex.magic hD0).trans accounts.magD))⟩
  have hIsM' : IsMktAcct progId (postDb.acctOrEmpty (b.key 1)) :=
    ⟨r1.owner_eq.trans ((congrArg ChainAcct.owner hEq1).trans accounts.ownM),
     r1.data_size_eq.trans ((congrArg (·.data.size) hEq1).trans accounts.szM),
     (congrArg Market.magic rM').trans (hIdAll.2.1.trans ((congrArg Market.magic hM0).trans accounts.magM))⟩
  have hIsP' : IsPflAcct progId (postDb.acctOrEmpty (b.key 2)) :=
    ⟨r2.owner_eq.trans ((congrArg ChainAcct.owner hEq2).trans accounts.ownP),
     r2.data_size_eq.trans ((congrArg (·.data.size) hEq2).trans (portfolioLayout_totalSize ▸ accounts.szP)),
     (congrArg PortfolioHeader.magic rP').trans
       (hIdAll.2.2.2.1.trans ((congrArg PortfolioHeader.magic hP0).trans accounts.magP))⟩
  have hCleanOf (k : Pubkey)
      (hNot : ¬ ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ex ++ dsS ∧ (metas[j]'hj).key = k) :
      AcctUntouched c postDb k :=
    ⟨fun a ha => (hAc.present k a hNot ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩,
     fun hN a' ha' => (hAc.absent k hNot hN a' ha').2⟩
  have h012 {k : Pubkey} {j : Nat} (hj : j < metas.length) (h0 : k ≠ b.key 0) (h1 : k ≠ b.key 1)
      (h2 : k ≠ b.key 2) (hm : j ∈ ([0, 1, 2] : List Nat)) (eq : (metas[j]'hj).key = k) : False := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact h0 eq.symm
    · exact h1 eq.symm
    · exact h2 eq.symm
  have hAbsR : AbsRel progId postDb { w with
      dex := mapUpdate w.dex (b.key 0) (Dex.read post (b.dataPtr 0))
      markets := mapUpdate w.markets (b.key 1) (Market.read post (b.dataPtr 1))
      portfolios := pfls', splBalances := spl' } := by
    rcases FI.splEff with ⟨_, hDsE, hSplE⟩ | ⟨_, hDsE, _, _, _, _, _, _, _, hSplE, hSplPost⟩
    · rw [hSplE]
      cases kLiqPfl with
      | none =>
        rw [hPflPost.2.1]
        exact absRel_dmp_step hR rfl accounts.hD (dex_size_val ▸ accounts.szD) accounts.hM (mkt_size_val ▸ accounts.szM)
          accounts.hP (pfl_size_val ▸ accounts.szP) r0.lookup hIsD' rD' r1.lookup hIsM' rM' r2.lookup hIsP' rP'
          (fun j => rL' j.val j.isLt) fun k h0 h1 h2 => hCleanOf k fun ⟨j, hj, hm, eq⟩ =>
            h012 hj h0 h1 h2 (by simpa [hPflPost.1, hDsE] using hm) eq
      | some kQ =>
        obtain ⟨b8, aQ, aQ', hExE, rfl, _, _, _, eQ, tQ, _, hQLk, hIsQ', _, hPflE, _⟩ := hPflPost
        rw [hPflE]
        exact absRel_trade1_step hR rfl accounts.hD (dex_size_val ▸ accounts.szD)
          accounts.hM (mkt_size_val ▸ accounts.szM) accounts.hP (pfl_size_val ▸ accounts.szP)
          eQ (pfl_size_val ▸ tQ.2.1) r0.lookup hIsD' rD' r1.lookup hIsM' rM' r2.lookup hIsP' rP'
          (fun j => rL' j.val j.isLt) hQLk hIsQ' rfl (fun _ => rfl) fun k h0 h1 h2 hQ =>
            hCleanOf k fun ⟨j, hj, hm, eq⟩ => by
              rw [hExE, hDsE, List.append_nil] at hm
              rcases List.mem_append.mp hm with hLeft | hRight
              · exact h012 hj h0 h1 h2 hLeft eq
              · obtain rfl := List.mem_singleton.mp hRight
                exact hQ eq.symm
    · rw [hSplE]
      obtain ⟨h5Pre, h5Sz, h3Pre, h3Sz, ⟨a5', h5Lk', h5Is', h5Am'⟩, ⟨a3', h3Lk', h3Is', _, _, _, h3Am'⟩⟩ :=
        hSplPost hTailMem fun j hj =>
          (List.mem_append.mp hj).elim (fun h => Or.inl (mem_012_lt3 h)) (fun h => Or.inr (hEx7 j h))
      exact absRel_liq_spl_step (kLiqPfl := kLiqPfl) (pV' := pVPost) hR rfl
        accounts.hD (dex_size_val ▸ accounts.szD) accounts.hM (mkt_size_val ▸ accounts.szM)
        accounts.hP (pfl_size_val ▸ accounts.szP) h5Pre h5Sz h3Pre h3Sz r0.lookup hIsD' rD' r1.lookup hIsM' rM'
        r2.lookup hIsP' rP' (fun j => rL' j.val j.isLt) h5Lk' h5Is' h5Am' h3Lk' h3Is' h3Am'
        (by
          cases kLiqPfl with
          | none => exact hPflPost.2.1
          | some kQ =>
            obtain ⟨b8, aQ, aQ', _, rfl, _, _, _, eQ, tQ, _, hQLk, hIsQ', _, hPflE, _⟩ := hPflPost
            exact ⟨aQ, aQ', ⟨pflOf aQ', fun j => legOf aQ' j.val⟩, eQ, pfl_size_val ▸ tQ.2.1, hQLk, hIsQ', rfl,
              fun _ => rfl, hPflE⟩)
        fun k h0 h1 h2 h5 h3 hQ => hCleanOf k fun ⟨j, hj, hm, eq⟩ => by
          rw [hDsE] at hm
          rcases List.mem_append.mp hm with hLeft | hRight
          · rcases List.mem_append.mp hLeft with h012M | hExM
            · exact h012 hj h0 h1 h2 h012M eq
            · obtain rfl := hEx7 j hExM
              cases kLiqPfl with
              | none => exact nomatch (hPflPost.1 ▸ hExM)
              | some kQ =>
                obtain ⟨b8, _, _, _, rfl, _⟩ := hPflPost
                exact hQ (congrArg some eq)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hRight
            rcases hRight with rfl | rfl
            · exact h5 eq.symm
            · exact h3 eq.symm
  unfold DMId at hIdAll
  rw [hD0, hM0, hP0] at hIdAll
  rw [hD0, hM0] at hKAll
  refine ⟨b.key 0, b.key 1, b.key 2, b.key 5, liqFee,
    dexOf accounts.oD, Dex.read post (b.dataPtr 0), mktOf accounts.oM, Market.read post (b.dataPtr 1),
    ⟨pflOf accounts.oP, fun j => legOf accounts.oP j.val⟩, pVPost, pfls', spl', hAbsR, hDexW,
    (hR.mktRel _ _).mpr ⟨accounts.oM, accounts.hM, ⟨accounts.ownM, accounts.szM, accounts.magM⟩, rfl⟩,
    (hR.pflRel _ _).mpr ⟨accounts.oP, accounts.hP,
      ⟨accounts.ownP, portfolioLayout_totalSize ▸ accounts.szP, accounts.magP⟩, rfl, fun _ => rfl⟩,
    (congrArg Market.dex accounts.rdM).trans accounts.mktDex,
    (congrArg PortfolioHeader.dex accounts.rdP).trans accounts.pflDex,
    hVKey.symm, hKAll, hIdAll.2.2.1, hIdAll.2.2.2.2, ?_, ?_, ?_⟩
  · cases kLiqPfl with
    | none =>
      refine Or.inl ⟨hPflPost.2.1, ?_⟩
      have hCr0 := hCredPre.trans hPflPost.2.2
      unfold CreditDelta at hCr0
      dsimp only [pVPost]
      rw [hD0, hP0] at hCr0
      exact hCr0
    | some kQ =>
      obtain ⟨b8, aQ, aQ', _, rfl, _, _, hNeQ, eQ, tQ, hQDex, _, _, hQDex', hPflE, hCr1⟩ := hPflPost
      refine Or.inr ⟨b8.key 7, ⟨pflOf aQ, fun j => legOf aQ j.val⟩, ⟨pflOf aQ', fun j => legOf aQ' j.val⟩,
        hNeQ, (hR.pflRel _ _).mpr ⟨aQ, eQ, tQ, rfl, fun _ => rfl⟩, hQDex, hQDex', hPflE, ?_⟩
      unfold CreditDelta at hCredPre
      dsimp only [pVPost]
      rw [hD0, hP0] at hCredPre
      omega
  · exact FI.splEff.imp (fun ⟨hZ, _, hS⟩ => ⟨hZ, hS⟩)
      (fun ⟨hPos, _, hNe, vB, lB, hV, hL, hLe, hNoOv, hS, _⟩ => ⟨hPos, b.key 3, vB, lB, hNe, hV, hL, hLe, hNoOv, hS⟩)
  · have hLeg0 : Leg.read (b.sPreCpi hCpi) (legPtrAt (b.dataPtr 2) slotIdx) = legOf accounts.oP slotIdx.toNat := by
      have h1 := Leg.read_eq_of_mem_agree (pf.leg hi).vl (fun x _ => (congrFun hMem0 x).symm)
      have h2 := AbstractKernelInvPfl.chain_leg_eq_read accounts.pf.vp accounts.agP hi
      rw [UInt64.ofNat_toNat] at h2
      exact h1.trans h2.symm
    have hLegMid : (legOf accounts.oP slotIdx.toNat).marketId = (mktOf accounts.oM).marketId := by
      have hLM := (findLegLoop_spec (h := hLoc)).2.elim
        (fun ⟨_, _, hPm, _⟩ => hPm.2) fun ⟨hM, _⟩ => absurd (hM ▸ hi) (by decide)
      have hLIn := (Leg.read_eq_of_memStackOr (pf.leg hi).vl hIn.1 (fun _ _ h => h)).trans hLeg0
      have hMIn := (Market.read_eq_of_memStackOr pf.vm hIn.1 (fun _ _ h => h)).trans hM0
      rw [hLIn] at hLM
      rw [hMIn] at hMidEq
      exact hLM.trans hMidEq
    obtain ⟨hTk, hEx, hEff⟩ := liq_settle_bd pf hi hSpIn hIn.1 hSettle hMem FI.mktEq hTailBD hM0 hP0 hLeg0
    have hSplClean : ∀ k vA, c.accts k = some vA → vA.isInitSplTokenV1 → k ≠ b.key 5 →
        AcctUntouched c postDb k ∨
        (∃ vA', postDb.accts k = some vA' ∧ vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧
          vA'.splOwner = vA.splOwner ∧ vA'.splDelegateOpt = vA.splDelegateOpt ∧
          vA.splAmount.toNat ≤ vA'.splAmount.toNat) := by
      intro k vA hk hSpl hv5
      by_cases hk3 : 0 < liqFee.toNat ∧ k = metaKeyOrZero metas 3
      · obtain ⟨hPos, hEq3⟩ := hk3
        have hEq3' := hEq3.trans (metaKeyOrZero_eq_bundle_key b 3)
        subst hEq3'
        rcases FI.splEff with ⟨rfl, _⟩ | ⟨_, _, _, _, lBal, _, hlBal, _, _, _, hSplPost⟩
        · exact absurd hPos (by decide)
        · obtain ⟨_, _, h3Pre, _, _, ⟨a3', h3Lk', h3Is', h3Mint', h3Own', h3Del', h3Am'⟩⟩ :=
            hSplPost hTailMem fun j hj =>
              (List.mem_append.mp hj).elim (fun h => Or.inl (mem_012_lt3 h)) (fun h => Or.inr (hEx7 j h))
          have hLBal : vA.splAmount.toNat = lBal :=
            hlBal vA.splAmount.toNat ((hR.splRel (b.key 3) vA.splAmount.toNat).mpr ⟨vA, hk, hSpl, rfl⟩)
          obtain rfl := Option.some.inj (hk.symm.trans h3Pre)
          exact Or.inr ⟨a3', h3Lk', h3Is', h3Mint', h3Own', h3Del', by omega⟩
      · refine Or.inl (hCleanOf k fun ⟨j, hj, hm, eq⟩ => ?_)
        rcases List.mem_append.mp hm with hLeft | hDsM
        · rcases List.mem_append.mp hLeft with h012M | hExM
          · exact h012 hj
              (fun h => absurd (hSpl.2.1.symm.trans ((congrArg (fun a : ChainAcct => a.data.size)
                (Option.some.inj ((h ▸ hk).symm.trans accounts.hD))).trans accounts.szD)) (by decide))
              (fun h => absurd (hSpl.2.1.symm.trans ((congrArg (fun a : ChainAcct => a.data.size)
                (Option.some.inj ((h ▸ hk).symm.trans accounts.hM))).trans accounts.szM)) (by decide))
              (fun h => absurd (hSpl.2.1.symm.trans ((congrArg (fun a : ChainAcct => a.data.size)
                (Option.some.inj ((h ▸ hk).symm.trans accounts.hP))).trans (portfolioLayout_totalSize ▸ accounts.szP)))
                (by decide)) h012M eq
          · obtain rfl := hEx7 j hExM
            cases kLiqPfl with
            | none => exact nomatch (hPflPost.1 ▸ hExM)
            | some kQ =>
              obtain ⟨b8, aQ, _, _, rfl, _, _, _, eQ, tQ, _⟩ := hPflPost
              exact absurd (hSpl.2.1.symm.trans ((congrArg (fun a : ChainAcct => a.data.size)
                (Option.some.inj ((eq ▸ hk).symm.trans eQ))).trans tQ.2.1)) (by decide)
        · rcases FI.splEff with ⟨rfl, hDsE, _⟩ | ⟨hPos, hDsE, _⟩
          · simp [hDsE] at hDsM
          · rw [hDsE] at hDsM
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hDsM
            rcases hDsM with rfl | rfl
            · exact hv5 eq.symm
            · exact hk3 ⟨hPos, eq.symm.trans (metaKeyOrZero_eq_bundle_key b 3).symm⟩
    have hKind : ∀ k, AcctUntouched c postDb k ∨
        ((∀ a, c.accts k = some a → a.owner = progId ∨ a.data.size = 165) ∧
          (∀ a, postDb.accts k = some a → a.owner = progId ∨ a.owner = splTokenProgId)) := by
      intro k
      by_cases hNot : ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ex ++ dsS ∧ (metas[j]'hj).key = k
      · obtain ⟨j, hj, hm, rfl⟩ := hNot
        refine Or.inr ?_
        rcases List.mem_append.mp hm with hLeft | hDsM
        · rcases List.mem_append.mp hLeft with h012M | hExM
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h012M
            rcases h012M with rfl | rfl | rfl
            · exact ⟨fun a ha => Or.inl (Option.some.inj (ha.symm.trans accounts.hD) ▸ accounts.ownD),
                fun a ha => Or.inl (Option.some.inj (ha.symm.trans r0.lookup) ▸ hIsD'.1)⟩
            · exact ⟨fun a ha => Or.inl (Option.some.inj (ha.symm.trans accounts.hM) ▸ accounts.ownM),
                fun a ha => Or.inl (Option.some.inj (ha.symm.trans r1.lookup) ▸ hIsM'.1)⟩
            · exact ⟨fun a ha => Or.inl (Option.some.inj (ha.symm.trans accounts.hP) ▸ accounts.ownP),
                fun a ha => Or.inl (Option.some.inj (ha.symm.trans r2.lookup) ▸ hIsP'.1)⟩
          · obtain rfl := hEx7 j hExM
            cases kLiqPfl with
            | none => exact nomatch (hPflPost.1 ▸ hExM)
            | some kQ =>
              obtain ⟨b8, aQ, aQ', _, rfl, _, _, _, eQ, tQ, _, hQLk, hIsQ', _⟩ := hPflPost
              exact ⟨fun a ha => Or.inl (Option.some.inj (ha.symm.trans eQ) ▸ tQ.1),
                fun a ha => Or.inl (Option.some.inj (ha.symm.trans hQLk) ▸ hIsQ'.1)⟩
        · rcases FI.splEff with ⟨_, hDsE, _⟩ | ⟨_, hDsE, _, _, _, _, _, _, _, _, hSplPost⟩
          · simp [hDsE] at hDsM
          · obtain ⟨h5Pre, h5Sz, h3Pre, h3Sz, ⟨a5', h5Lk', h5Is', _⟩, ⟨a3', h3Lk', h3Is', _⟩⟩ :=
              hSplPost hTailMem fun j hj =>
                (List.mem_append.mp hj).elim (fun h => Or.inl (mem_012_lt3 h)) (fun h => Or.inr (hEx7 j h))
            rw [hDsE] at hDsM
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hDsM
            rcases hDsM with rfl | rfl
            · exact ⟨fun a ha => Or.inr (Option.some.inj (ha.symm.trans h5Pre) ▸ h5Sz),
                fun a ha => Or.inr (Option.some.inj (ha.symm.trans h5Lk') ▸ h5Is'.1)⟩
            · exact ⟨fun a ha => Or.inr (Option.some.inj (ha.symm.trans h3Pre) ▸ h3Sz),
                fun a ha => Or.inr (Option.some.inj (ha.symm.trans h3Lk') ▸ h3Is'.1)⟩
      · exact Or.inl (hCleanOf k hNot)
    exact ⟨⟨⟨slotIdx.toNat, hi⟩, shortfall, fun h => hTk (hModeEq.trans (of_decide_eq_true h)),
      hLegMid, hEx, hEff⟩, (metaKeyOrZero_eq_bundle_key b 1).symm,
      (metaKeyOrZero_eq_bundle_key b 2).symm, (metaKeyOrZero_eq_bundle_key b 0).symm, hSplClean, hKind⟩
end Percolator.Verify.AbstractCoreLiqBridge
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreLiqBridge."
