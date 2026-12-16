import Percolator.Verify.AbstractMarketSumsLaw
import LeanSVM.Verify.Hygiene

/-!
# One-time factorization of `handleTradeWithMatcher` (Op 23) (Issue #171, keystone)

`handleTradeWithMatcher_split` steps the compiled handler ONCE on a serialized transaction: account
prefix (dex, taker and LP portfolios owned, matcher program and context checked), the stack setup
(`mktArr`, request buffer, prep context) at `sBefore`, the offer-prep loop to `sPrepCpi`, the matcher CPI
call with its exact arguments to `afterCpi`, the return-header validation and settle-context setup to
`settlePre`, and the settle loop as the remaining call. It reuses the existing block specs
(`op23_setup'`, `prepMatcherOffersLoop_spec`, `matcherCall_spec`, `op23_tail`). The settle loop itself is
factored per iteration in `AbstractExactCoreSpecMatcherLoop`.
-/

namespace Percolator.Verify.AbstractExactCoreSpecMatcherHandler

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.FrameAuto LeanSVM.Verify.AgaveAuto
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition AbstractTradeWire3 AbstractMarketSumsT1 AbstractMarketSumsT3
open AbstractMarketSumsT4 TypedChainSums AbstractMarketSumsTransport TxCommitFrame CpiInvokeAuto Classical

/-- Factorization of a successful `handleTradeWithMatcher` run on the bundle `b`: decoded offer count,
    owned accounts, matcher-context facts, stack layout, the intermediate states and the sub-program runs
    (prep loop, matcher CPI, settle loop) with frame facts between them. -/
structure MatcherSplit {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix w.progId metas.length) (sPost : SvmState) where
  k8 : UInt8
  hk8 : k8.toUInt64.toNat ≤ 8
  hK8Ix : k8.toUInt64.toNat = min (if 2 ≤ ix.size then (byteArrayRead ix 1).toNat else 0) MAX_LEGS.toNat
  hMLen : 6 + k8.toUInt64.toNat ≤ metas.length
  mktArr : Ptr
  ctxBuf : Ptr
  argsBuf : Ptr
  afterCpi : SvmState
  settlePre : SvmState
  dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX
  taker : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO
  lp : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO
  mkts : ∀ j (hj : j < k8.toUInt64.toNat), Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET
  hNd5 : b.nonDup ⟨5, by omega⟩ = true
  hOwn5Ne : (b.acct ⟨5, by omega⟩).owner ≠ w.progId
  h5Ge : ACC_MEM_LO.toNat ≤ (b.slotPtr 5).toNat
  h5NW : (b.slotPtr 5).toNat + 88 + (b.acct ⟨5, by omega⟩).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64
  hMcSz : 16 + k8.toUInt64.toNat * 16 ≤ (b.acct ⟨5, by omega⟩).data.size
  hWr5 : metaIsWritable metas (b.key ⟨5, by omega⟩) = true
  hMag : afterCpi.readU32 (b.dataPtr 5 + 0) = MAGIC_MRET
  hArgsCtx : argsBuf.toNat + 32 ≤ ctxBuf.toNat
  hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat
  hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat
  hSettleSpLo : 8 * 3368 + 2300 ≤ settlePre.stackSp.toNat
  hSettleSpHi : settlePre.stackSp.toNat ≤ argsBuf.toNat
  hSettleC1 : settlePre.readU64 (ctxBuf + 8) = mktArr
  hSettleC3 : settlePre.readU64 (ctxBuf + 24) = k8.toUInt64
  hSettleC4 : settlePre.readU64 (ctxBuf + 32) = argsBuf
  hSettleStack : MemBelowBoundOr (ctxBuf.toNat + 40) afterCpi settlePre (fun _ => False)
  hSettleMemPre : MemStackOr b.sPre settlePre (b.inDirtySlots [5])
  hSettleMktArr : ∀ j, j < k8.toUInt64.toNat →
    settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j)
  hTail : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf 0 settlePre = .ok () sPost
  reqBuf : Ptr
  sBefore : SvmState
  sPrepCpi : SvmState
  hBefSp : sBefore.stackSp = ctxBuf
  hCtxReq : ctxBuf.toNat + 56 ≤ reqBuf.toNat
  hReqMkt : reqBuf.toNat + 416 ≤ mktArr.toNat
  hBefReq : sBefore.readU8 (reqBuf + 0) = 2
  hBefC0 : sBefore.readU64 (ctxBuf + 0) = AccountView.keyPtr (b.slotPtr 0)
  hBefC1 : sBefore.readU64 (ctxBuf + 8) = b.progIdPtr
  hBefC3 : sBefore.readU64 (ctxBuf + 24) = mktArr
  hBefC4 : sBefore.readU64 (ctxBuf + 32) = reqBuf
  hBefC5 : sBefore.readU64 (ctxBuf + 40) = k8.toUInt64
  hPrep : prepMatcherOffersLoop (b.slotPtr 6) ctxBuf 0 sBefore =
    .ok (b.slotPtr (6 + k8.toUInt64.toNat)) sPrepCpi
  hPrepSp : sPrepCpi.stackSp = ctxBuf
  hPrepMem : MemStackOr b.sPre sPrepCpi (b.inDirtySlots [])
  hCall : cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr (6 + k8.toUInt64.toNat)) (b.slotPtr 3) reqBuf
      (((32 + k8.toUInt64 * 48) <<< 8) ||| 3) sPrepCpi = .ok () afterCpi ∨
    cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) 0 0 reqBuf (((32 + k8.toUInt64 * 48) <<< 8) ||| 1) sPrepCpi =
      .ok () afterCpi
  hCpiSp : afterCpi.stackSp = sPrepCpi.stackSp - 256
  hAfterMem : MemStackOr b.sPre afterCpi (b.inDirtySlots [5])
  hSettleSp : settlePre.stackSp.toNat = argsBuf.toNat

/-- Op 23 (`tradeWithMatcher`), stepped once: every successful run on a serialized transaction factors
    as a `MatcherSplit`. -/
theorem handleTradeWithMatcher_split (w : TypedWorld)
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sPost : SvmState} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) =
      .ok () sPost) : Nonempty (MatcherSplit (w := w) (fullBundle hB w.progId) sPost) := by
  have valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix w.progId hCpi) ACC_MEM_LO
      (fullBundle hB w.progId).specs (UInt64.ofNat ix.size) := (fullBundle hB w.progId).validInputWithCpi hCpi
  have hSpLen : (fullBundle hB w.progId).specs.length = metas.length := txAccSpecs_length c metas signers
  unfold handleTradeWithMatcher at hRun
  svm_symexec hRun
  cases valid.parseIxOnly_valid.symm.trans hparse
  unfold TradeWithMatcherPrefixAccs.unpack unpack6 at hRun
  rw [bind_assoc] at hRun
  svm_peel_prefix hRun with valid
  dsimp only at hRun hreq_1 hreq_2
  svm_symexec hRun 32 using [pubkeyIsZero]
  cases (valid.nextCursor_at (by omega)).symm.trans hcursor
  have hIx2 : 2 ≤ ix.size := by
    have h20 : 20 ≤ (UInt64.ofNat ix.size).toNat := UInt64.le_iff_toNat_le.mp hreq.2
    have hIxLt : ACC_MEM_LO.toNat + 8 + totalAccsBytes (fullBundle hB w.progId).specs + 8 + ix.size + 32 < 2 ^ 64 :=
      hB.2.2
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h20
    omega
  have hByte1 : (serializeTxWithCpi c metas signers ix w.progId hCpi).readU8
      (afterAccsPtr ACC_MEM_LO (fullBundle hB w.progId).specs + 8 + 1) = byteArrayRead ix 1 := by
    have hIx := TxBuilderAuto.readIxByte (fullBundle hB w.progId) 1 (by omega)
    have hMem := congrFun ((fullBundle hB w.progId).sPreCpi_mem hCpi)
      (afterAccsPtr ACC_MEM_LO (fullBundle hB w.progId).specs + 8 + 1)
    exact hMem.trans hIx
  generalize hk8Def : (serializeTxWithCpi c metas signers ix w.progId hCpi).readU8
    (afterAccsPtr ACC_MEM_LO (fullBundle hB w.progId).specs + 8 + 1) = k8 at hreq_1 hreq_2 hreq_6 hRun hByte1
  simp only [serializeTxWithCpi_readU8, serializeTxWithCpi_readU32, serializeTxWithCpi_readU64,
    serializeTxWithCpi_readPubkey, serializeTxWithCpi_accOwner, serializeTxWithCpi_mem] at *
  have hk8Nat : k8.toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_1.2
  have hK8Ix : k8.toUInt64.toNat =
      min (if 2 ≤ ix.size then (byteArrayRead ix 1).toNat else 0) MAX_LEGS.toNat := by
    simp only [hIx2, ↓reduceIte, ← hByte1]
    have hMax : MAX_LEGS.toNat = 8 := rfl
    have hTo : k8.toUInt64.toNat = k8.toNat := UInt8.toNat_toUInt64 k8
    rw [hMax, ← hTo]
    omega
  have hB1 := hB.1
  have hNLe := UInt64.le_iff_toNat_le.mp hreq_2
  simp only [hSpLen, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at hNLe
  have hMLen : 6 + k8.toUInt64.toNat ≤ metas.length := by omega
  let programSlot : Fin metas.length := ⟨4, by omega⟩
  let contextSlot : Fin metas.length := ⟨5, by omega⟩
  let b := fullBundle hB w.progId
  have canonical (i : Fin metas.length) := nonDup_of_marker_above hB w.progId i.isLt (s := b.sPre) fun _ _ => rfl
  have dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX :=
    .of_checks (canonical ⟨0, by omega⟩ h_nd_0) (by decide) hrequireWritable howned howned_1 howned_2
  have taker : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨1, by omega⟩ h_nd_1) (by decide) hrequireWritable_1 howned_3 howned_1_1 howned_2_1
  have lp : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨3, by omega⟩ h_nd_3) (by decide) hrequireWritable_2 howned_4 howned_1_2 howned_2_2
  have hNd4 := canonical programSlot h_nd_4
  have hNd5 := canonical contextSlot h_nd_5
  obtain ⟨h5Ge, h5NW, hI5⟩ := b.slot_info hNd5
  have hProg4Ne : b.key programSlot ≠ w.progId := fun hEq =>
    hkeyNe_1 ((b.lift_read_keyPtr hNd4).trans (hEq.trans b.lift_progId.symm))
  have hOwn5Ne : (b.acct contextSlot).owner ≠ w.progId := by
    have hEq : (b.acct contextSlot).owner = b.key programSlot := by
      rw [← hI5.2.2.1, ← b.lift_read_keyPtr hNd4]
      exact hkey_4
    exact hEq.symm ▸ hProg4Ne
  have hMcSz : 16 + k8.toUInt64.toNat * 16 ≤ (b.acct contextSlot).data.size := by
    have fit : _ ≤ (UInt64.ofNat (b.acct contextSlot).data.size).toNat :=
      UInt64.le_iff_toNat_le.mp (hI5.2.2.2.2.1 ▸ hreq_6)
    u64_arith
  rw [hSpLen] at hRun
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  obtain ⟨mktArr, reqBuf, ctxBuf, sBefore, hBody, hBefSp, hBefHdl, hCtxLo, hCtxReq, hReqMkt, hMktHi,
    hBefMem, hReq, hBefC0, hBefC1, hBefC3, hBefC4, hBefC5⟩ := op23_setup' (h := hRun) rfl
  obtain ⟨afterMkts, sPrepCpi, hPrep, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨hPrepSp, hPrepHdl, hPrepOut, rfl, hPrepMkts⟩ :=
    prepMatcherOffersLoop_spec hB w.progId (i := 0) (k := k8.toUInt64) (Nat.zero_le _) hk8Nat hMLen
      hCtxReq hReqMkt hMktHi (fun x hx => hBefMem x (not_or_intro (by omega) id)) hBefC1 hBefC3 hBefC4 hBefC5 hPrep
  have hPSp := congrArg UInt64.toNat (hPrepSp.trans hBefSp)
  have hPrepMem : MemStackOr b.sPre sPrepCpi (b.inDirtySlots []) :=
    fun x hx => (hPrepOut x (.inr (.inl (Nat.le_trans hMktHi (Nat.le_of_not_lt fun h => hx (Or.inl h)))))).trans
      (hBefMem x fun h => hx (h.imp_right False.elim))
  have hPrepReq : sPrepCpi.mem reqBuf = 2 :=
    (hPrepOut _ (Or.inl (by omega))).trans (by simpa only [SvmState.readU8, UInt64.add_zero] using hReq)
  obtain ⟨afterCpi, hTail, hCall, hCpiSp', hAfterMem, hAfterStack, -⟩ : ∃ sAfter,
      (_ : SolanaM Unit) sAfter = .ok () sPost ∧
      (cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr (6 + k8.toUInt64.toNat)) (b.slotPtr 3) reqBuf
          (((32 + k8.toUInt64 * 48) <<< 8) ||| 3) sPrepCpi = .ok () sAfter ∨
        cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) 0 0 reqBuf (((32 + k8.toUInt64 * 48) <<< 8) ||| 1) sPrepCpi =
          .ok () sAfter) ∧
      sAfter.stackSp = sPrepCpi.stackSp - 256 ∧ MemStackOr b.sPre sAfter (b.inDirtySlots [5]) ∧
      (∀ p len, CallerStackWindow sPrepCpi p len → AccMemUnchanged sPrepCpi sAfter p len) ∧
      b.key programSlot ≠ splTokenProgId := by
    rcases AbstractTradeAndLiqSpecs.ifRun hBody with ⟨hExtra, hBody⟩ | ⟨_, hBody⟩
    · svm_symexec hBody using [@isNonDupAcc]
      obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      have h6k := UInt64.le_iff_toNat_le.mp hExtra
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at h6k
      refine ⟨sAfter, hJp, Or.inl hBr, ?_⟩
      rw [Percolator.Verify.AbstractTradeAndLiqSpecs.matcherCpi_three] at hBr
      have hNdExtra := nonDup_of_marker_above hB w.progId (j := 6 + k8.toUInt64.toNat) (by omega)
        (fun x hx => hPrepMem x (by
          rintro (hStk | ⟨j, hjM, _, _⟩)
          · omega
          · cases hjM)) (by assumption)
      exact matcherCall_spec programSlot contextSlot ⟨6 + k8.toUInt64.toNat, by omega⟩ ⟨3, by omega⟩
        (Or.inr ⟨rfl, ⟨hNdExtra, rfl⟩, lp.nd, rfl⟩) hNd4 hNd5 hPol (hPrepHdl.trans hBefHdl) (by omega) (by omega)
        (by omega) hPrepReq (packedLen_pos hk8Nat (by decide)) hPrepMem hBr
    · obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      refine ⟨sAfter, hJp, Or.inr hBr, ?_⟩
      rw [Percolator.Verify.AbstractTradeAndLiqSpecs.matcherCpi_single] at hBr
      exact matcherCall_spec programSlot contextSlot contextSlot contextSlot (Or.inl rfl) hNd4 hNd5 hPol
        (hPrepHdl.trans hBefHdl) (by omega) (by omega) (by omega) hPrepReq (packedLen_pos hk8Nat (by decide))
        hPrepMem hBr
  have hAfterSpN : afterCpi.stackSp.toNat + 256 = ctxBuf.toNat := by
    have : (256 : UInt64).toNat = 256 := rfl
    rw [hCpiSp', hPrepSp, hBefSp, u64_sub_toNat_noWrap (by omega)]
    omega
  obtain ⟨hMag, -, -, argsBuf, settlePre, hTail, hSettleSp, hArgsCtx, hSettleStack, hSettleC1, hSettleC3,
    hSettleC4⟩ := op23_tail ⟨by omega, by omega⟩ hAfterSpN (by omega) hTail
  refine ⟨⟨k8, hk8Nat, hK8Ix, hMLen, mktArr, ctxBuf, argsBuf, afterCpi, settlePre, dex, taker, lp,
    fun j hj => (hPrepMkts j (Nat.zero_le _) hj).2.2, hNd5, hOwn5Ne, h5Ge, h5NW, hMcSz,
    hI5.2.2.2.2.2.2.1.mp hrequireWritable_3, hMag,
    by omega, by omega, hMktHi, by omega, by omega, hSettleC1, hSettleC3, hSettleC4, hSettleStack,
    AgaveAuto.CpiFrame.append hAfterMem (hSettleStack.to_memStackOr (by omega)), fun j hj => by
      have hmb := u64_add_ofNat_toNat_noWrap (a := mktArr) (k := j * 8) (by omega)
      refine (readU64_eq_of_mem_agree (by omega) fun x hx => ?_).trans (hPrepMkts j (Nat.zero_le _) hj).2.1
      unfold inSpanNat at hx
      exact (hSettleStack x (not_or_intro (by omega) id)).trans
        (hAfterStack mktArr 64 ⟨by omega, hMktHi⟩ x (show inSpanNat mktArr 64 x from ⟨by omega, by omega⟩)).symm,
    hTail, reqBuf, sBefore, sPrepCpi, hBefSp, hCtxReq, hReqMkt, hReq, hBefC0, hBefC1, hBefC3, hBefC4,
    hBefC5, hPrep, hPrepSp.trans hBefSp, hPrepMem, hCall, hCpiSp', hAfterMem, hSettleSp⟩⟩

end Percolator.Verify.AbstractExactCoreSpecMatcherHandler

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecMatcherHandler."
