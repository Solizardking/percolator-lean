import Percolator.Verify.AbstractCoreRelWireT4Commit
import LeanSVM.Verify.Hygiene

/-!
# `AbstractCoreRelWire`: `tradeWithMatcher` preserves any lawful sum

Op 23 runs the matcher CPI, then the settle loop over up to eight markets. `matcher_link` ties each
market to the transaction's DEX, `settleDelta` gives the multi-market delta and `commit_multi` the
commit, so `tradeWithMatcher_preserves` holds for every `L` with a `SumLaw`.
-/

namespace Percolator.Verify.AbstractCoreRelWireT4

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ChainLegSum
open LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.FrameAuto LeanSVM.Verify.AgaveAuto
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition AbstractTradeWire3
open TypedChainSums TxCommitFrame CpiInvokeAuto Classical
open AbstractCoreRelWireBase AbstractCoreRelWireLaw AbstractCoreRelWireRules AbstractCoreRelWireCore
open AbstractCoreRelWireT3
open AbstractCoreRelWireT4Loop AbstractCoreRelWireT4Commit
open AbstractCoreLiveTradeSettle (qf_cond owned_valid owned_quad)
open AbstractCoreLiveMatcherSetup (op23_setup')

variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {sPost : SvmState}
variable {L : Meas}

/-- Every market passed to Op 23 names the transaction's DEX (the `Market.require_dex` gate of the prep
loop). -/
theorem matcher_link (w : TypedWorld) {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    {k8 : UInt8} (hk : k8 = (serializeTxWithCpi c metas signers ix w.progId hCpi).readU8
      (afterAccsPtr ACC_MEM_LO (fullBundle hB w.progId).specs + 8 + 1)) (j : Nat) (hj : j < k8.toUInt64.toNat) :
    (Market.read (fullBundle hB w.progId).sPre ((fullBundle hB w.progId).dataPtr (6 + j))).dex =
      readPubkey (fullBundle hB w.progId).sPre (AccountView.keyPtr ((fullBundle hB w.progId).slotPtr 0)) := by
  have valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix w.progId hCpi) ACC_MEM_LO
      (fullBundle hB w.progId).specs (UInt64.ofNat ix.size) := (fullBundle hB w.progId).validInputWithCpi hCpi
  have hSpLen : (fullBundle hB w.progId).specs.length = metas.length := txAccSpecs_length c metas signers
  unfold handleTradeWithMatcher at hRun
  svm_symexec hRun
  cases valid.parseIxOnly_valid.symm.trans hparse
  unfold TradeWithMatcherPrefixAccs.unpack unpack6 at hRun
  rw [bind_assoc] at hRun
  svm_peel_prefix hRun with valid
  svm_symexec hRun 32 using [pubkeyIsZero]
  cases (valid.nextCursor_at (by omega)).symm.trans hcursor
  rw [← hk] at hreq_1 hreq_2 hRun
  simp only [serializeTxWithCpi_readU8, serializeTxWithCpi_readU32, serializeTxWithCpi_readU64,
    serializeTxWithCpi_readPubkey, serializeTxWithCpi_accOwner, serializeTxWithCpi_mem] at *
  have hk8Nat : k8.toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_1.2
  have hNLe := UInt64.le_iff_toNat_le.mp hreq_2
  simp only [hSpLen, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at hNLe
  have hMLen : 6 + k8.toUInt64.toNat ≤ metas.length := by omega
  let b := fullBundle hB w.progId
  have nd0 := nonDup_of_marker_above hB w.progId (j := 0) (by omega) (s := b.sPre) (fun _ _ => rfl) h_nd_0
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  obtain ⟨mktArr, reqBuf, ctxBuf, sBefore, hBody, hBefSp, hBefHdl, hCtxLo, hCtxReq, hReqMkt, hMktHi,
    hBefMem, hReq, hBefC0, hBefC1, hBefC3, hBefC4, hBefC5⟩ := op23_setup' (h := hRun) rfl
  obtain ⟨afterMkts, sPrepCpi, hPrep, -⟩ := (bind_ok_iff ..).mp hBody
  have hdk : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr 0)).toNat ∧
      (AccountView.keyPtr (b.slotPtr 0)).toNat + 32 ≤ 2 ^ 64 := by
    obtain ⟨hGe0, hNW0, -⟩ := b.slot_info (i := ⟨0, by omega⟩) nd0
    have hGe : ACC_MEM_LO.toNat ≤ (b.slotPtr 0).toNat := hGe0
    have hNW : (b.slotPtr 0).toNat + 88 + (b.acct ⟨0, by omega⟩).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hNW0
    have hOff : ABI.accKeyOffset.toNat = 8 := rfl
    have e : (AccountView.keyPtr (b.slotPtr 0)).toNat = (b.slotPtr 0).toNat + 8 := by
      unfold AccountView.keyPtr
      rw [u64_add_toNat_noWrap (by omega), hOff]
    omega
  exact prepLink hB w.progId (i := 0) hk8Nat hMLen hCtxReq hReqMkt hMktHi
    (fun x hx => hBefMem x (not_or_intro (by omega) id)) hBefC0 hBefC1 hBefC3 hBefC4 hBefC5 hdk hPrep j
    (Nat.zero_le _) hj

/-- Op 23 (`tradeWithMatcher`) preserves the market-credit sum: every settled leg is `Delta L`-exact,
    and only the DEX, the `k` markets and the foreign context slot can change. -/
theorem tradeWithMatcher_preserves (law : SumLaw L) (w : TypedWorld) {hCpi : VerifyCpiHandler} (inv : w.Inv c)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (sums : Sums L w.progId c w.dexKey)
    (run : LiveOp.tradeWithMatcher.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) =
      .ok () sPost) :
    Sums L w.progId (commitTx c metas signers sPost) w.dexKey := by
  obtain ⟨k8, mcAcct, mktArr, _, ctxBuf, argsBuf, _, afterCpi, settlePre, hkByte, _, hk8Nat, hMLen, dex, taker, lp,
    _, hNd5, hWr5, hProg4Ne, h5Ge, h5NW, hMcSz, hMcSome, hMcOwnEq, _, _, _, _, _, _, _, hMag, hArgsFit, hCtxMkt,
    hMktHi, hSpLo, hSpHi, hSettleStack, hSettleMemPre, hSettleC1, hSettleC3, hSettleC4, mkts, hSettleMktArr,
    hTail⟩ := AbstractCoreLiveMatcherPrefix.matcher_prefix hB hPol run
  let contextSlot : Fin metas.length := ⟨5, by omega⟩
  let b := fullBundle hB w.progId
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h5Ge : ACC_MEM_LO.toNat ≤ (b.slotPtr 5).toNat := h5Ge
  have h5NW : (b.slotPtr 5).toNat + 88 + (b.acct contextSlot).data.size < 2 ^ 64 := h5NW
  have hMcSz : 16 + k8.toUInt64.toNat * 16 ≤ (b.acct contextSlot).data.size := hMcSz
  obtain ⟨-, -, -, hMktsOut, hLoopMem, -⟩ :=
    settleMatcherOffersLoop_spec_full b (i := 0) (k := k8.toUInt64) (s := settlePre) (Nat.zero_le _) hk8Nat hMLen
      hArgsFit hCtxMkt hMktHi hSpLo hSpHi hSettleC1 hSettleC3 hSettleC4 dex taker lp mkts
      (fun j _ => hSettleMktArr j) hTail
  have hLoopStack := MemBelowBoundOr.to_memStackOr (by omega) hLoopMem
  have h5DP : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hMcEnd (x : Ptr) (hx : inSpanNat (b.dataPtr 5) (16 + k8.toUInt64.toNat * 16) x) :
      sPost.mem x = afterCpi.mem x :=
    (cleanSlotData _ (hLoopStack.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) hNd5
      (by simp +arith) hMcSz hx).trans
        (hSettleStack x (not_or_intro (Nat.not_lt.mpr (Nat.le_trans (by omega) hx.1)) id))
  have same {j : Fin metas.length} {size : UInt64} {magic : UInt32} (o : Owned b j size magic) (hne : j.val ≠ 5) :
      AccMemUnchanged b.sPre settlePre (b.dataPtr j.val) size :=
    fun _ hx => (cleanSlotData _ hSettleMemPre o.nd (by simpa using hne) o.fits hx).symm
  have dv := owned_valid dex
  have hDPreEq := Dex.read_eq_of_mem_agree dv (same dex (show 0 ≠ 5 by decide))
  have hSlot5Magic : ∀ a', (commitTx c metas signers sPost).accts (b.key contextSlot) = some a' →
      a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET := by
    refine fun a' hCommit5 => (Nat.lt_or_ge _ 4).imp id fun hGe4 => ?_
    have byte (off : Nat) (lt : off < 4) := commitTx_slot_readU8 c metas signers sPost (j := 5) (by omega) rfl
      (b.hNonDup contextSlot hNd5) hWr5 hCommit5 off (by omega)
    have four : (4 : UInt64).toNat = 4 := rfl
    have valid : SpanValid (b.dataPtr 5) 4 := ⟨by omega, by omega⟩
    refine (rb_u32_of_mem (s := afterCpi) (off := 0) (sz := 4) (fun off lt => ?_) valid (by decide)).trans hMag
    have at_ := u64_add_ofNat_toNat_noWrap (a := b.dataPtr 5) (k := off) (by omega)
    exact (byte off lt).trans (hMcEnd (b.dataPtr 5 + UInt64.ofNat off) ⟨by omega, by omega⟩)
  have k0 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = b.key ⟨0, by omega⟩ :=
    b.lift_read_keyPtr (i := ⟨0, by omega⟩) dex.nd
  have loop := settleDelta law b (i := 0) (k := k8.toUInt64) (s := settlePre) (Nat.zero_le _) hk8Nat hMLen
    hArgsFit hCtxMkt hMktHi hSpLo hSpHi hSettleC1 hSettleC3 hSettleC4 dex taker lp mkts
    (fun j _ => hSettleMktArr j) hTail
  have sameM (j : Nat) (hj : j < k8.toUInt64.toNat) :
      Market.read settlePre (b.dataPtr (6 + j)) = Market.read b.sPre (b.dataPtr (6 + j)) := by
    have ov := owned_valid (mkts j hj)
    have sm := same (mkts j hj) (show 6 + j ≠ 5 by omega)
    exact Market.read_eq_of_mem_agree ov sm
  have sums_eq : mSum L (fun j => b.dataPtr (6 + j)) k8.toUInt64.toNat settlePre =
      mSum L (fun j => b.dataPtr (6 + j)) k8.toUInt64.toNat b.sPre :=
    sumListMap_congr _ _ _ fun j hj => by rw [sameM j (List.mem_range.mp hj)]
  rw [sums_eq, hDPreEq] at loop
  exact commit_multi (sPost := sPost) b k8.toUInt64.toNat (by omega) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩
    contextSlot rfl rfl rfl rfl dex taker lp mkts inv sums (hSettleMemPre.trans_union hLoopStack)
    ⟨mcAcct, hMcSome, hMcOwnEq ▸ hProg4Ne⟩ hSlot5Magic
    (fun j hj => (matcher_link w hB run hkByte j hj).trans k0) (fun j hj => (sameM j hj) ▸ hMktsOut j hj) loop

end Percolator.Verify.AbstractCoreRelWireT4

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreRelWireT4."
