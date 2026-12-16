/-
  Percolator.Verify.AbstractToken2022LiqTail — Token-2022 liquidation tail across both fee
  and takeover modes (`finish_tail`, `core`).
-/
import Percolator.Verify.AbstractToken2022LiqFee
import Percolator.Verify.AbstractToken2022Dmp
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractToken2022LiqTail

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.FrameAuto LeanSVM.Verify.AgaveAuto LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.Kernels.Specs.InvMkt
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractTradeWire1 Percolator.Verify.AbstractTradeWire2
open Percolator.Verify.AbstractKernelInvPfl Percolator.Verify.TypedLiqPhases Percolator.Verify.AbstractLiqMode1Base
open Percolator.Verify.TypedLiqId Percolator.Verify.TypedLiqEnv4
open Percolator.Verify.TypedLiqMeta (MPq)
open Percolator.Verify.TypedVaultWire (DirtyOK)
open Percolator.Verify.AbstractToken2022Scope Percolator.Verify.AbstractToken2022Simple
open Percolator.Verify.AbstractToken2022Vault Percolator.Verify.AbstractToken2022LiqFee

section LiquidationTail
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

/-- Finish liquidation after the optional fee transfer across both liquidation modes. -/
private theorem finish_tail {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sFee sPost : SvmState} {dsS : List Nat} {fee : Nat}
    {slotIdx n shortfall rawClose curSlot mid freshCtx : UInt64} {mode side : UInt8}
    (hnd : ∀ i, b.nonDup i = true) (hInv : Inv w c) (P : DMPCtx c metas signers ix w.progId)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)) (hi : slotIdx.toNat < 8)
    (hN : Input.numAccounts ACC_MEM_LO (b.sPreCpi hCpi) = .ok n (b.sPreCpi hCpi))
    (FS : AbstractToken2022LiqFee.FeeStage w b hCpi sFee slotIdx dsS fee)
    (hTail : liqTail (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) (b.slotPtr 6) b.progIdPtr n shortfall
      mode side rawClose curSlot mid freshCtx slotIdx sFee = .ok () sPost) :
    Facts w (.live .liquidate) c (commitTx c metas signers sPost) := by
  have preMem : (b.sPreCpi hCpi).mem = b.sPre.mem := rfl
  have agP : DataAgrees (b.sPreCpi hCpi) (b.dataPtr 2) P.oP := P.agP
  have dexRead : dexOf P.oD = Dex.read (b.sPreCpi hCpi) (b.dataPtr 0) :=
    P.rdD.trans (dmp_dex_mem preMem (b.dataPtr 0)).symm
  have marketRead := P.rdM.trans (dmp_mkt_mem preMem (b.dataPtr 1)).symm
  have pflRead := chain_hdr_eq_read pf.vp agP
  have mdex := (congrArg Market.dex (dmp_mkt_mem preMem (b.dataPtr 1))).trans P.mktDex
  have pdex := (congrArg PortfolioHeader.dex (dmp_hdr_mem preMem (b.dataPtr 2))).trans P.pflDex
  have hL := b.hLen
  have nd (i : Nat) (hi : i < 7) : NdSlot c metas signers i (by omega) := b.hNonDup ⟨i, hi⟩ (hnd ⟨i, hi⟩)
  have charged (same : b.key 0 = w.dexKey) :
      TrackedPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.sPreCpi hCpi) sFee fee := by
    obtain ⟨a, _, hd, _, _, cons, _, _, _, _, _, _, markets, portfolios⟩ := id hInv
    obtain rfl : a = P.oD := Option.some.inj (hd.symm.trans (same ▸ P.hD))
    exact FS.keeps (marketRead ▸ markets _ _ P.hM ⟨P.ownM, P.szM, P.magM⟩
        ((congrArg Market.dex marketRead).trans mdex |>.trans same))
      (dexRead ▸ cons) (dmp_gsum_of_pflMmExact pflRead (fun j hj => chain_leg_eq_read pf.vp agP hj)
        (portfolios _ _ P.hP ⟨P.ownP, portfolioLayout_totalSize ▸ P.szP, P.magP⟩
          ((congrArg PortfolioHeader.dex pflRead).trans pdex |>.trans same)))
  have feeHdr {j : Nat} (hj : j < metas.length) (ndj : NdSlot c metas signers j hj) (clean : j ∉ dsS) :
      AccMemUnchanged b.sPre sFee (b.slotPtr j) 88 := fun _ hx =>
    (mem_clean FS.foot hj ndj clean (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
  suffices body : ∃ ex, MemStackOr sFee sPost (DirtyData b ([0, 1, 2] ++ ex)) ∧ (∀ j ∈ ex, j = 7) ∧
      (∀ j (hj : j < metas.length), j ∈ ex → (metas[j]'hj).key ≠ w.vaultKey ∧
        (b.key 0 ≠ w.dexKey → (metas[j]'hj).key ≠ w.dexKey) ∧
        ((NdSlot c metas signers j hj → AccMemUnchanged b.sPre sPost (b.slotPtr j) 88) →
          DirtyOK w c (commitTx c metas signers sPost) (metas[j]'hj).key)) ∧
      DMId (b.sPreCpi hCpi) sPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) ∧
      (b.key 0 = w.dexKey → TrackedPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.sPreCpi hCpi) sPost fee) by
    obtain ⟨ex, tail, ex7, extra, ident, kept⟩ := body
    let post := commitTx c metas signers sPost
    have hdr (j : Nat) (hj : j < metas.length) (ndj : NdSlot c metas signers j hj) (noFee : j < 3 ∨ j = 7) :
        AccMemUnchanged b.sPre sPost (b.slotPtr j) 88 :=
      (feeHdr hj ndj fun h => absurd (FS.hdsS j h) (by omega)).trans fun _ hx =>
        (mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl) hj ndj nofun (Or.inr rfl)
          (Nat.le_add_right _ _) hx).symm
    have read (i : Fin 7) (small : i.val < 3) (wr : metaIsWritable metas (b.key i) = true) :=
      (TxCommitFrame.readback_of_header (b := b) (i := i) ⟨hnd i, wr⟩
        (hdr i.val (by omega) (nd i.val i.isLt) (.inl small))).1
    have rd := read 0 (by decide) P.wD
    obtain ⟨splDok, splOut⟩ := FS.splCommit tail fun j h =>
      (List.mem_append.mp h).elim (.inl ∘ lt3) fun e => .inr (ex7 j e)
    have all {Q : ∀ j, j < metas.length → Prop} (q0 : Q 0 (by omega)) (q1 : Q 1 (by omega)) (q2 : Q 2 (by omega))
        (qe : ∀ j hj, j ∈ ex → Q j hj) (qs : ∀ j hj, j ∈ dsS → Q j hj) :
        ∀ j hj, j ∈ [0, 1, 2] ++ ex ++ dsS → Q j hj := fun j hj mem =>
      (List.mem_append.mp mem).elim (fun mem => (List.mem_append.mp mem).elim (fun small => by
        obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by simpa using small
        · exact q0
        · exact q1
        · exact q2) (qe j hj)) (qs j hj)
    have size := rd.data_size_eq.trans ((congrArg (·.data.size) (acctOrEmpty_eq_of_lookup P.hD)).trans P.szD)
    have good := all (Q := fun j hj => DirtyOK w c post (metas[j]'hj).key)
      (.sized P.hD rd.lookup (P.szD ▸ by decide) (size ▸ by decide) (size ▸ by decide)
        fun hr => absurd (P.magD.symm.trans hr.2.2) (by decide))
      (TypedVaultWire.market_dirty (b := b) (i := 1) P.hM ⟨P.ownM, P.szM, P.magM⟩ (read 1 (by decide) P.wM)
        (ident.2.2.1.trans (congrArg Market.dex marketRead.symm))
        (ident.2.1.trans (congrArg Market.magic marketRead.symm)) fun key =>
        let out := kept (mdex.symm.trans ((congrArg Market.dex marketRead).symm.trans key))
        ⟨out.1, out.2.2.2.1.trans (congrArg mktFrozenFields marketRead.symm)⟩)
      (portfolio_dirty (b := b) (i := 2) P.hP ⟨P.ownP, portfolioLayout_totalSize ▸ P.szP, P.magP⟩
        (read 2 (by decide) P.wP) (ident.2.2.2.2.trans (congrArg PortfolioHeader.dex pflRead.symm))
        fun key => (kept (pdex.symm.trans ((congrArg PortfolioHeader.dex pflRead).symm.trans key))).2.2.1)
      (fun j hj e => (extra j hj e).2.2 fun ndj => hdr j hj ndj (.inr (ex7 j e))) splDok
    have avoidDirty : SlotsAvoid c metas signers
        (fun k => ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ex ++ dsS ∧ (metas[j]'hj).key = k)
        (fun x => (DirtyData b ([0, 1, 2] ++ ex) x ∨ b.inDirtySlots dsS x) ∨ x.toNat < ACC_MEM_LO.toNat) :=
      fun j hj ndj clean x hx => slot_avoid b hj ndj (fun h => clean ⟨_, by omega, List.mem_append_right _ h, rfl⟩)
        (inSlotHeaderOrData_sub_inSlotFull (serializeTx_slot_info c metas signers ix w.progId b.hB hj ndj).2.1 hx)
        (Or.inl fun h => clean ⟨j, hj, List.mem_append_left _ h, rfl⟩)
    have ac := (accountFrame_of_avoid (pid := w.progId) (s := b.sPreCpi hCpi) b.hB rfl · avoidDirty)
      ((FS.foot.trans tail).weaken fun _ h => h.elim (Or.imp_left
        (Or.imp_left fun ⟨j, hj, m, n, s⟩ => ⟨j, hj, List.mem_append_left _ m, n, s⟩)) (Or.inl ∘ Or.inl))
    apply stepFacts_core hInv _ (fun k a clean ha =>
      (ac.present k a clean ha).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩) ac.absent
      fun _ ⟨j, hj, mem, keyEq⟩ => keyEq ▸ good j hj mem
    intro dA vA hdA hvA typed vaultKey buckets init mint owner delegate back
    obtain ⟨v', hv', typedV, mintV, ownerV, delV, balV⟩ := splOut vA hvA (fun nSpl =>
      (ac.present w.vaultKey vA (fun ⟨j, hj, mem, eq⟩ => all (Q := fun j hj => (metas[j]'hj).key ≠ w.vaultKey)
        ((key_ne hInv P.hD P.szD).1 (by decide)) ((key_ne hInv P.hM P.szM).1 (by decide))
        ((key_ne hInv P.hP P.szP).1 (by decide)) (fun j hj e => (extra j hj e).1) nSpl
        j hj mem eq) hvA).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩) init delegate
    by_cases same : b.key 0 = w.dexKey
    · obtain rfl : dA = P.oD := Option.some.inj (hdA.symm.trans (same ▸ P.hD))
      obtain ⟨_, cons, _, _, quote, pda, vbal⟩ := kept same
      have dr : dexOf (post.acctOrEmpty (b.key 0)) = Dex.read sPost (b.dataPtr 0) :=
        rd.readStruct (svm_codec Dex) (size_le P.hD P.szD)
      have orig : b.acct 0 = P.oD := acctOrEmpty_eq_of_lookup P.hD
      have dx : IsDexAcct w.progId (post.acctOrEmpty (b.key 0)) :=
        ⟨rd.owner_eq.trans (orig ▸ P.ownD), rd.data_size_eq.trans (orig ▸ P.szD),
          (congrArg Dex.magic dr).trans (ident.1.trans ((congrArg Dex.magic dexRead.symm).trans P.magD))⟩
      rw [ite_eq_left same] at balV
      have eqQ := (congrArg Dex.quoteMint dr).trans (quote.trans (congrArg Dex.quoteMint dexRead.symm))
      refine ⟨_, v', same ▸ rd.lookup, dx, (congrArg Dex.vaultPda dr).trans
        (pda.trans ((congrArg Dex.vaultPda dexRead.symm).trans vaultKey)), dr ▸ cons, eqQ,
        hv', typedV, mintV.trans (mint.trans eqQ.symm), ownerV.trans owner, delV, ?_, ?_, nofun⟩
      rw [dexRead] at back
      all_goals simp only [dr, dexRead]
      all_goals omega
    · obtain ⟨d', hd', dow, dda⟩ : ∃ d', post.accts w.dexKey = some d' ∧
          d'.owner = dA.owner ∧ d'.data = dA.data := by
        rcases FS.dexNe same tail (fun j h => (List.mem_append.mp h).elim (.inl ∘ lt3)
            fun e => .inr (ex7 j e)) with hDexNe | hDexKeep
        · obtain ⟨d', hd', dow, dda, _⟩ := ac.present w.dexKey dA (fun ⟨j, hj, mem, eq⟩ =>
            all (Q := fun j hj => (metas[j]'hj).key ≠ w.dexKey) same ((key_ne hInv P.hM P.szM).2 (by decide))
              ((key_ne hInv P.hP P.szP).2 (by decide)) (fun j hj e => (extra j hj e).2.1 same)
              hDexNe j hj mem eq) hdA
          exact ⟨d', hd', dow, dda⟩
        · exact hDexKeep dA hdA
      have dexEq : dexOf d' = dexOf dA := congrArg Dex.readBytes dda
      rw [ite_eq_right same] at balV
      exact ⟨d', v', hd', ⟨dow.trans typed.1, dda ▸ typed.2.1, (congrArg Dex.magic dexEq).trans typed.2.2⟩,
        dexEq ▸ vaultKey, dexEq ▸ buckets, congrArg Dex.quoteMint dexEq,
        hv', typedV, (congrArg Dex.quoteMint dexEq).symm ▸ mintV.trans mint, ownerV.trans owner, delV,
        Nat.le_trans (congrArg Dex.vaultBalance dexEq ▸ back) balV,
        Nat.add_le_add balV (Nat.le_of_eq (congrArg (·.vaultBalance.toNat) dexEq)), nofun⟩
  by_cases hm1 : mode = 1
  · subst hm1
    obtain ⟨hn9, lq, lo, hlq, _, hG, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ hTail
    have agree6 := FS.agree6 hnd
    obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB hCpi b hnd agree6
      (b.slot_hdr_info_of_unchanged (hnd 0) (feeHdr (by omega) (nd 0 (by decide))
        fun h => absurd (FS.hdsS 0 h) (by decide))).1 hN hn9 pf (size_le P.hD P.szD) (size_le P.hM P.szM)
      (size_le P.hP P.szP) hlq hG
    have h8 := b8.hLen
    have nd7 : NdSlot c metas signers 7 (by omega) := b8.hNonDup 7 ts.canonical
    obtain ⟨oQ, eQ, typed, hdrQ, legsQ⟩ := ts.account
    have zQ : oQ.data.size = PflOff.size.toNat := portfolioLayout_totalSize ▸ typed.2.1
    obtain ⟨n7, n7d⟩ := (key_ne hInv eQ zQ).imp (· (by decide)) (· (by decide))
    have hz7 : (c.acctOrEmpty (metas[7]'(by omega)).key).data.size = PflOff.size.toNat :=
      acctOrEmpty_eq_of_lookup eQ ▸ zQ
    obtain ⟨hU2, hK2, -, hVg, hQgs⟩ := mode1_rest pf hi ts.frame FS.room rest
    have victim {x : Ptr} (h : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) : DirtyData b [0, 1, 2, 7] x :=
      let ⟨j, hj, mem, nj, lo, hi⟩ := dirty_lift (pflFoot_inDirty b hnd P h)
      ⟨j, hj, List.mem_append_left [7] mem, nj, lo, hi⟩
    refine ⟨[7], hU2.2.2.2.weaken fun x hx => hx.elim victim fun h => h.elim (victim ∘ .inl) fun h =>
        h.elim (victim ∘ .inr ∘ .inl) (span7_dirty b8 ts.canonical hz7),
      fun _ => List.mem_singleton.mp, fun j hj mem => ?_, FS.id.trans hU2.1, fun same => ?_⟩
    · obtain rfl := List.mem_singleton.mp mem
      refine ⟨n7, fun _ => n7d, fun header => portfolio_dirty eQ typed (TxCommitFrame.readback_of_header (b := b8)
        (i := 7) ⟨ts.canonical, ts.writable⟩ (header nd7)).1
        (hU2.2.1.2.2.2.2.trans (congrArg PortfolioHeader.dex hdrQ.symm)) fun key => ?_⟩
      have kept := charged (ts.dex.symm.trans ((congrArg PortfolioHeader.dex hdrQ).symm.trans key))
      exact hQgs kept.1 kept.2.1
        (dmp_gsum_of_pflMmExact hdrQ legsQ ((AbstractToken2022Dmp.uPred_old w hInv _ _ eQ).2 ⟨typed, key⟩))
    · obtain ⟨m1, c1, g1, k1, q1, v1, balance⟩ := charged same
      obtain ⟨m2, c2, k2, q2, v2⟩ := hK2 m1 c1
      exact ⟨m2, c2, hVg FS.act g1, k2.trans k1, q2.trans q1, v2.trans v1,
        (congrArg (·.toNat + fee) hU2.2.2.1).trans balance⟩
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ slotIdx hm1] at hTail
    obtain ⟨tId, tDex, tMem, _, tG⟩ := mode0_id_frame_gsum pf hi side _ curSlot (FS.room.mono (by omega)) hTail
    refine ⟨[], tMem.weaken fun x h => dirty_lift (pflFoot_inDirty b hnd P h), nofun, nofun, FS.id.trans tId,
      fun same => ?_⟩
    obtain ⟨m1, c1, g1, k1, mint, pda, balance⟩ := charged same
    obtain ⟨m2, k2, _⟩ := mode0_conditional pf hi side _ curSlot (FS.room.mono (by omega)) hTail m1 c1
    exact ⟨m2, tDex ▸ c1, tG FS.act g1, k2.trans k1, tDex ▸ mint, tDex ▸ pda,
      (congrArg (·.vaultBalance.toNat + fee) tDex).trans balance⟩

end LiquidationTail

/-- Executed liquidation preserves custody and records in both fee and takeover modes. -/
theorem core {w : TypedWorld} {c metas signers ix hCpi sPost}
    (hB : AgaveTxBounds c metas signers ix) (hInv : Inv w c)
    (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
    (scope : Token2022TransferScope w .liquidate c metas signers ix)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hScope : w.VaultSeedScope .liquidate metas)
    (hRun : LiveOp.liquidate.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    Inv w (commitTx c metas signers sPost) ∧ w.Frozen c (commitTx c metas signers sPost) := by
  have hPol := policy.toAgave
  have h22 := TypedToken2022Guard.token2022NoOwnerEscalation_of_policy policy
  have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
      curSlot, mid, shortfall, freshCtx, sIn, sSettle, sFresh, hP⟩ := liq_prefix_state hSp0
    (fun _ _ _ _ _ _ _ _ _ hu hc hm hp => (liquidation_accounts hB hCpi hu hc hm hp).choose_spec.choose_spec.1) hRun
  obtain ⟨hU, hN, hDMP, hMD, hPD, hVM, _, _, hi, _, _, _, hIn, hLoc, hSettle, hFr, hStAll, -,
    liqFee, sFeeIn, sFee, hSt, hMP, hLe, _, hFeeBlk, hTail⟩ := hP
  obtain ⟨b, accounts, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts hB hCpi hU hDMP hMD hPD
  have hSpIn : StackRoom sIn 56 := StackStep.room_after (need := 56) (k := 40) (hSp0.mono (by omega)) hIn.2
  have hA := (findLegLoop_spec (h := hLoc)).2.elim (·.2.2.1.1) fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨c2, -, hact⟩ := o13_settle_cert pf hi hSpIn hA hSettle
  have hMem : MemStackOr sSettle sFeeIn (fun _ => False) := MemStackOr.trans_same hFr.1 hSt.2.1
  obtain ⟨hHdr, hLeg⟩ := pfl_read_frame pf hMem (fun _ _ h => h)
  have hAct : (Leg.read sFeeIn (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx)).active ≠ 0 := by
    rwa [hLeg slotIdx hi, hact]
  have cert := ((o13_stack_cert pf hIn.1).trans c2).trans (o13_stack_cert pf hMem)
  have room : StackRoom sFeeIn (448 + 456) :=
    StackStep.room_after (k := 336 + 56) (hSp0.mono (by omega)) (hStAll.trans hSt.1)
  obtain ⟨dsS, fee, FS⟩ := AbstractToken2022LiqFee.fee_stage accounts pf hnd hInv hPol policy scope h22 hSig hScope hi
    room cert hAct (congrArg PortfolioHeader.capital hHdr) (congrArg Leg.lockedMm (hLeg slotIdx hi)) hMP hLe hVM hFeeBlk
  have facts := finish_tail (b := b) (hCpi := hCpi) (sFee := sFee) (mode := mode) (side := side)
    hnd hInv accounts pf hi hN FS hTail
  exact ⟨facts.1, facts.2.1⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractToken2022LiqTail."
end Percolator.Verify.AbstractToken2022LiqTail
