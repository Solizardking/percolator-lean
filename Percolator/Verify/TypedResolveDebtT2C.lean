import Percolator.Verify.TypedResolveDebtT2Fee
import Percolator.Verify.TypedResolveDebtT2B
import Percolator.Verify.TypedResolveDebtT1
import LeanSVM.Verify.Hygiene

/-!
# Liquidation Prefix & Commit Helpers for Op 12 (`liquidate`, Issue #158)

Provides `liq_prefix_debt` (extending `liq_prefix_state` with exact `mode`, `mid`, `side`,
`rawB`, and `Leg.require_market` readbacks) and `debt_commit_mode0` / `debt_commit_mode1`
(lifting `DebtChainInv` across `commitTx` with 1 or 2 modified portfolios and fee-CPI slots).
-/

namespace Percolator.Verify.TypedResolveDebtT2C

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open TypedChainComposition TypedPnlSolvent TypedResolveFrontedDebt
open TypedTradeWire1 TypedTradeWire2 TypedLiqPhases AbstractLiqMode1Base TypedLiqId TypedLiqEnv4
open TypedKernelInvPfl AbstractMarketSumsTransport AbstractMarketSumsT1 AbstractMarketSumsT2
open AgaveAuto TxCommitFrame
open TypedResolveDebtBase TypedResolveDebtLegOps TypedResolveDebtT1A TypedResolveDebtT1Clear
open TypedResolveDebtT2FeeA TypedResolveDebtT2Fee

/-- Extended prefix split of `handleLiquidate` retaining `mode`, `mid`, `side`, `rawB`, and `Leg.require_market`. -/
theorem liq_prefix_debt {input : Ptr} {s sPost : SvmState} (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
      checkDMP dex mkt victim pid s = .ok () s →
      Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim))
    (h : handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
      (sIn sSettle sFresh : SvmState),
      LiqPrefix input s sPost dex mkt victim liqTok mint vault tokProg slice pid mode side n reqQty rawB slotIdx
        curSlot mid shortfall freshCtx sIn sSettle sFresh ∧
      loadOptU8 slice.ptr slice.len 1 s = .ok mode s ∧
      mid = (Market.read sIn mkt.dataPtr).marketId ∧
      Leg.require_market (legPtrAt victim.dataPtr slotIdx) mkt.keyPtr PErr.marketMismatch sIn = .ok () sIn ∧
      side = (Leg.read sIn (legPtrAt victim.dataPtr slotIdx)).side ∧
      rawB = (Leg.read sIn (legPtrAt victim.dataPtr slotIdx)).rawBasis := by
  unfold handleLiquidate at h
  obtain ⟨⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid⟩, hParse, h⟩ :=
    bind_pureM_ok (liqUnpack_pure _) h
  obtain ⟨n, hn, h⟩ := bind_pureM_ok (PureM.numAccounts _) h
  obtain ⟨mode, hModeLoad, h⟩ := bind_pureM_ok (loadOptU8_pure _ _ _) h
  obtain ⟨hMode, h⟩ := bind_require_ok h
  obtain ⟨reqQty, _, h⟩ := bind_pureM_ok (loadOptU64_pure _ _ _) h
  obtain ⟨⟨⟩, hDMP, h⟩ := bind_pureM_ok (checkDMP_pure dex mkt victim pid) h
  iterate 2 obtain ⟨⟨⟩, linked, h⟩ := bind_pureM_ok (PureM.requireKeyEq _ _ _) h
  have pf := hPF dex mkt victim liqTok mint vault tokProg slice pid hParse hDMP ‹_› ‹_›
  obtain ⟨⟨⟩, hVM, h⟩ := bind_pureM_ok (vaultMint_pure _ _ _ _) h
  obtain ⟨⟨⟩, hKN, h⟩ := bind_pureM_ok (PureM.requireKeyNe _ _ _) h
  obtain ⟨_, h⟩ := bind_require_ok (bind_loadU8_ok h)
  obtain ⟨curSlot, sIn, hClock, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨cm, cs, cr⟩ := getClockSlot_stk (hSp.mono (by omega)) hClock
  have hSpIn := cs.room_after (need := 2008) hSp
  obtain ⟨⟨⟩, _, h⟩ := bind_pureM_ok (oracleFresh_pure _ _) h
  obtain ⟨mid, hMidLoad, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨slotIdx, hLoc, h⟩ := bind_pureM_ok (findLegLoop_pureM _ _ _) h
  obtain ⟨hIndex, h⟩ := bind_require_ok h
  obtain ⟨⟨⟩, hLM, h⟩ := bind_pureM_ok (legRequireMarket_pure _ _ _) h
  obtain ⟨side, hSideLoad, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨rawB, hRawLoad, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨hOpen, h⟩ := bind_require_ok h
  obtain ⟨-, h⟩ := bind_require_ok (bind_loadU64_ok h)
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIndex)
  have hMidEq : mid = (Market.read sIn mkt.dataPtr).marketId := ((rawLoadU64_ok_iff ..).mp hMidLoad).1
  have hSideEq : side = (Leg.read sIn (legPtrAt victim.dataPtr slotIdx)).side :=
    ((rawLoadU8_ok_iff ..).mp hSideLoad).1
  have hRawEq : rawB = (Leg.read sIn (legPtrAt victim.dataPtr slotIdx)).rawBasis :=
    ((rawLoadU64_ok_iff ..).mp hRawLoad).1
  obtain ⟨shortfall, sSettle, hSettle, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hKS, hStS⟩ := settle_keeps pf hi curSlot (mode == 0) (hSpIn.mono (by omega)) hSettle
  have hSpS := hStS.room_after (need := 1952) hSpIn
  unfold PortfolioHeader.get_capital Leg.get_lockedMm Leg.get_cachedMm Leg.get_posPnl at h
  svm_peel_ext_all h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hOpen
  let cap := (PortfolioHeader.read sSettle victim.dataPtr).capital
  let leg := Leg.read sSettle (legPtrAt victim.dataPtr slotIdx)
  let close := liqRawClose shortfall cap leg.lockedMm reqQty rawB
  let tail ctx := liqPostFresh dex mkt victim liqTok mint vault tokProg (legPtrAt victim.dataPtr slotIdx) leg.posPnl
    close (rawB - close) cap leg.lockedMm leg.cachedMm shortfall mode side
    (liqTail dex mkt victim tokProg pid n shortfall mode side close curSlot mid ctx slotIdx)
  suffices joined : ∃ ctx u, Stk sSettle u 240 ∧ TypedLiqMeta.MPq sSettle u ∧ tail ctx u = .ok () sPost by
    obtain ⟨ctx, u, total, metadata, rest⟩ := joined
    have steps : StackStep s u 336 := (cs.trans (hStS.trans (k2 := 240) total.2)).mono (by decide)
    obtain ⟨fee, feeIn, feeOut, mathStep, meta', out⟩ :=
      liqPostFresh_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (steps.room_after (hSp.mono (by decide))) rest
    exact ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
      curSlot, mid, shortfall, ctx, sIn, sSettle, u,
      ⟨hParse, hn, hDMP, ‹_›, ‹_›, hVM, hKN, of_decide_eq_true hMode, hi, hOpen.1,
        UInt64.lt_iff_toNat_lt.mp hOpen.2, cr, ⟨cm, cs⟩, hLoc, hSettle, total, steps,
        (LiqKeeps.of_stk pf ⟨cm, cs⟩).trans (hKS.trans (LiqKeeps.of_stk pf total)), fee, feeIn, feeOut, mathStep,
        (((TypedLiqMeta.MPq.of_pres TypedLiqMeta.mp_clock TypedLiqMeta.pp_clock hClock).trans
          (TypedLiqMeta.MPq.of_pres (TypedLiqMeta.mp_settle _ _ _ _ _ _)
            (TypedLiqMeta.pp_settle _ _ _ _ _ _) hSettle)).trans metadata).trans meta', out⟩,
      hModeLoad, hMidEq, hLM, hSideEq, hRawEq⟩
  svm_symexec +split h
  all_goals
    change (checkAllLegsFreshLoop victim.dataPtr freshCtx curSlot 0 false >>= fun _ => tail freshCtx) sSettle₈ =
      .ok () sPost at h
    clear_value tail
    obtain ⟨⟨⟩, u, loop, rest⟩ := (bind_ok_iff ..).mp h
    have before : TypedLiqMeta.MPq sSettle sSettle₈ := by
      rw [hsSettle₈, hsSettle₇, hsSettle₆, hsSettle₅, hsSettle₄, hsSettle₃, hsSettle₂, hsSettle₁]
      exact ⟨rfl, rfl, rfl⟩
    exact ⟨_, u, Stk.trans (k1 := 48) (k2 := 192) ⟨by svm_frame_close, hstack⟩
        (checkAllLegsFreshLoop_stack _ _ _ 0 false (hstack.room_after (hSpS.mono (by decide))) loop),
      before.trans (TypedLiqMeta.MPq.of_pres (TypedLiqMeta.mp_cafl _ _ _ _ _ 0 rfl)
        (TypedLiqMeta.pp_cafl _ _ _ _ _ 0 rfl) loop), rest⟩

theorem unpack_liq_slice {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix) (b : TxSlotBundle c metas signers ix pid 7)
    {dex mkt victim liqTok mint vault tokProg : AccountView} {slice : LeanSVM.ByteSlice} {pidPtr : Ptr}
    (hParse : LiquidateBaseAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) =
      .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pidPtr)
        (serializeTxWithCpi c metas signers ix pid hCpi)) :
    slice = TxBuilderAuto.ixSlice b := by
  have hv : ValidSerializedInput (serializeTxWithCpi c metas signers ix pid hCpi) ACC_MEM_LO
      (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
    serializeTxWithCpi_valid_input_of_bounds c metas signers ix pid hCpi bounds
  unfold LiquidateBaseAccs.unpack unpack7 at hParse
  svm_peel_prefix hParse with hv
  simp only [pure_ok_iff, Prod.mk.injEq] at hParse
  obtain ⟨⟨_, _, _, _, _, _, _, rfl, _⟩, _⟩ := hParse
  rfl

theorem loadOptU8_ix1 {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler} {n : Nat}
    (b : TxSlotBundle c metas signers ix pid n) {v : UInt8}
    (h : loadOptU8 (TxBuilderAuto.ixSlice b).ptr (TxBuilderAuto.ixSlice b).len 1 (b.sPreCpi hCpi) =
      .ok v (b.sPreCpi hCpi)) :
    v = if 2 ≤ ix.size then byteArrayRead ix 1 else 0 := by
  unfold loadOptU8 at h
  have hLen : (TxBuilderAuto.ixSlice b).len.toNat = ix.size := by
    change (UInt64.ofNat ix.size).toNat = ix.size
    have := b.hB.2.2
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have h1 : (1 : UInt64).toNat = 1 := rfl
  by_cases h2 : 2 ≤ ix.size
  · have hLt : (1 : UInt64) < (TxBuilderAuto.ixSlice b).len := UInt64.lt_iff_toNat_lt.mpr (by omega)
    rw [ite_eq_left hLt] at h
    have hv := ((rawLoadU8_ok_iff ..).mp h).1
    rw [ite_eq_left h2, hv]
    change (b.sPreCpi hCpi).mem ((TxBuilderAuto.ixSlice b).ptr + UInt64.ofNat 1) = byteArrayRead ix 1
    rw [congrFun (b.sPreCpi_mem hCpi) _]
    exact TxBuilderAuto.readIxByte b 1 (by omega)
  · have hNlt : ¬ (1 : UInt64) < (TxBuilderAuto.ixSlice b).len := fun hl => by
      have := UInt64.lt_iff_toNat_lt.mp hl
      omega
    rw [ite_eq_right hNlt] at h
    rw [ite_eq_right h2]
    exact ((pure_ok_iff ..).mp h).1

/-- Shared non-modified key preservation for `liquidate` commit (covers `Dex`, tokens `[3, 5]`, and framed keys). -/
theorem liq_other_key_pres {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {u t : SvmState} {ds ex : List Nat}
    (P : DMPCtx c metas signers ix w.progId) (hnd : ∀ i, b.nonDup i = true)
    (fee : DebtFeeAccounting b hCpi u ds)
    (tail : MemStackOr u t (DirtyData b ([0, 1, 2] ++ ex))) (ex7 : ∀ j ∈ ex, j = 7)
    {k : Pubkey} (hk1 : k ≠ b.key 1) (hk2 : k ≠ b.key 2)
    (hkEx : ∀ j (hj : j < metas.length), j ∈ ex → (metas[j]'hj).key ≠ k) :
    TokenKeyPres w.progId c (commitTx c metas signers t) k := by
  obtain ⟨header, frame⟩ := debt_commit_frames hnd fee tail ex7
  have slots : ∀ j ∈ [0, 1, 2] ++ ex, j < 3 ∨ j = 7 := by
    intro j hit
    rcases List.mem_append.mp hit with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
    · exact .inr (ex7 j h)
  by_cases hk0 : k = b.key 0
  · subst k
    have rd := (TxCommitFrame.readback_of_header (b := b) (i := 0) ⟨hnd 0, P.wD⟩
      (header 0 (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 0 (hnd 0)) (.inl (by decide)))).1
    have oldD : b.acct 0 = P.oD := acctOrEmpty_eq_of_lookup P.hD
    refine Or.inl ⟨fun a' ha' => ?_, fun a ha => ?_⟩
    · cases Option.some.inj (rd.lookup.symm.trans ha')
      have hSz := rd.data_size_eq.trans (oldD ▸ P.szD)
      exact ⟨fun h => (by decide : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat) (hSz.symm.trans h.2.1),
        fun h => (by decide : Dex.size.toNat ≠ Market.size.toNat) (hSz.symm.trans h.2.1)⟩
    · cases Option.some.inj (P.hD.symm.trans ha)
      have hMag : byteArrayReadU32 P.oD.data 0 = MAGIC_DEX := by
        simpa only [dexOf, Dex.readBytes] using P.magD
      exact ⟨fun h => (by decide : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat) (P.szD.symm.trans h.2.1),
        fun h => (by decide : Dex.size.toNat ≠ Market.size.toNat) (P.szD.symm.trans h.2.1),
        fun h => ((by decide : MAGIC_DEX ≠ MAGIC_CLOSED) (hMag.symm.trans h.2.2)).elim⟩
  by_cases dirty : ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ex ++ ds ∧ (metas[j]'hj).key = k
  · obtain ⟨j, hj, hit, key⟩ := dirty
    rcases List.mem_append.mp hit with body | token
    · rcases List.mem_append.mp body with small | ext
      · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by simpa using small
        · exact (hk0 key.symm).elim
        · exact (hk1 key.symm).elim
        · exact (hk2 key.symm).elim
      · exact (hkEx j hj ext key).elim
    · exact key ▸ fee.tokens tail slots j hj token
  · exact Or.inr ⟨fun a ha => frame.present k a dirty ha, fun hn a' ha' => (frame.absent k dirty hn a' ha').2⟩

#print axioms liq_prefix_debt
#print axioms liq_other_key_pres

end Percolator.Verify.TypedResolveDebtT2C

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtT2C."
