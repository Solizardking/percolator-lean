import Percolator.Verify.TypedInsDelayedExitMath
import Percolator.Verify.TypedInsRequestCloseExists
import Percolator.Verify.TypedCoreCpiDischarge
import LeanSVM.Verify.Hygiene

/-!
# Real-Chain Request/Withdraw Serialization & Commit Bridges (Issue #148)

Bridges compiled `InsuranceModule.dispatch` Op 4 (`RequestWithdraw`) and Op 2 (`Withdraw`)
directly through real `Chain` states (`serializeTxWithCpi`, `commitTx`, and
`serializeLinkedInsTx`) using `ProtectedInsReceipt` — ZERO `InsCrossTxSync` assumption!
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsDelayedExitBridge

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedWithdrawQueueNiAgave Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.TypedShareLedgerOps Percolator.Verify.TypedInsRequestCloseExists
open Percolator.Verify.TypedInsWithdrawExists Percolator.Verify.TypedCoreCpiDischarge

/-- Serialized `SvmState` for `InsuranceModule.dispatch` Op 2 (`Withdraw`) with `coreId`
    linked for committed Core -> SPL Token `TransferChecked` CPI writeback. -/
def serializeLinkedInsTx (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (modId coreId : Pubkey) : SvmState :=
  { serializeTxWithCpi c metas sg ix modId
      (calleeLinkedProgramCpiHandler coreId Core.dispatch defaultCpiHandler) with
    linkedCalleeProgs := [pubkeyToBytes coreId] }

theorem serializeLinkedInsTx_readU64 (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (modId coreId : Pubkey) (p : Ptr) :
    (serializeLinkedInsTx c metas sg ix modId coreId).readU64 p =
      (serializeTx c metas sg ix modId).readU64 p := rfl

theorem serializeLinkedInsTx_slot (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (modId coreId : Pubkey) :
    (serializeLinkedInsTx c metas sg ix modId coreId).slot = c.slot := rfl

/-- Exact delayed-withdrawal readiness obligation consumed by `EndToEndPoolHyps.delayed`. -/
abbrev DelayedReady (s : SvmState) (pool rec : AccountView) (ix : LeanSVM.ByteSlice) : Prop :=
  s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) > 0 →
    0 < s.readU64 (AccountView.dataPtr rec + InsRecOff.pendingWithdrawShares) ∧
    s.readU64 (ix.ptr + 1) ≤
      s.readU64 (AccountView.dataPtr rec + InsRecOff.pendingWithdrawShares) ∧
    s.readU64 (AccountView.dataPtr rec + InsRecOff.withdrawUnlockSlot) ≤ s.slot

/-- Lift `handleWithdraw_end_to_end` to compiled `InsuranceModule.dispatch` on opcode `2`. -/
theorem ins_withdraw_dispatch_end_to_end {kind : UInt8} {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : EndToEndPoolHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg
      percProg progId ix ins)
    (kindByte : s.readU8 (pool.dataPtr + InsPoolOff.poolKind) = kind)
    (hop : s.readU8 (ix.ptr + 0) = 2) :
    ∃ sPost, InsuranceModule.dispatch input s = .ok () sPost ∧
      handleWithdraw input s = .ok () sPost ∧
      sPost.readU64 (pool.dataPtr + InsPoolOff.totalShares) =
        s.readU64 (pool.dataPtr + InsPoolOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
      sPost.readU64 (receipt.dataPtr + InsRecOff.shares) =
        s.readU64 (receipt.dataPtr + InsRecOff.shares) - s.readU64 (ix.ptr + 1) ∧
      (0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins → ∃ payout : UInt64,
        payout.toNat = wdPayNat s ix pool.dataPtr receipt.dataPtr ins ∧
        splBalance sPost destTok = splBalance s destTok + payout ∧
        splBalance sPost vault = splBalance s vault - payout ∧
        sPost.readU64 (mkt.dataPtr + poolCashOff kind) =
          s.readU64 (mkt.dataPtr + poolCashOff kind) - payout) := by
  obtain ⟨sPost, hWd, hTot, hSh, hPay⟩ := handleWithdraw_end_to_end H kindByte
  have hLen1 : decide (ix.len ≥ 1) = true := by
    have h := H.parsed.ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact decide_eq_true (UInt64.le_trans (by decide : (1 : UInt64) ≤ 9) h.2)
  refine ⟨sPost, ?_, hWd, hTot, hSh, hPay⟩
  unfold InsuranceModule.dispatch
  rw [bind_run H.parsed.parse]
  refine bind_step (TypedInsWithdrawExists.guard hLen1) ?_
  refine bind_step ((loadU8_ok_iff ix.ptr 0 2 s s).mpr ⟨hop.symm, rfl⟩) ?_
  exact hWd

/-- Committed Op 4 (`RequestWithdraw`) establishes `ProtectedInsReceipt` on the committed chain
    and leaves all other accounts (including pool and market) untouched. -/
theorem commit_request_protected_receipt {cPre : Chain} {metasR : List TxAccMeta}
    {sgR : List Pubkey} {ixR : ByteArray} {modId poolKey rKey ownerKey : Pubkey}
    {hCpiR : VerifyCpiHandler} {kind : UInt8} {s1 : SvmState}
    {poolR recR ownerR mktR : AccountView} {ixSlice : LeanSVM.ByteSlice} {progIdR : Ptr}
    (boundsR : AgaveTxBounds cPre metasR sgR ixR)
    (Hreq : ReqHyps (serializeTxWithCpi cPre metasR sgR ixR modId hCpiR) kind ACC_MEM_LO
      poolR recR ownerR mktR ixSlice progIdR)
    (hReqK : handleRequestWithdrawK kind ACC_MEM_LO
      (serializeTxWithCpi cPre metasR sgR ixR modId hCpiR) = .ok () s1)
    (hPostR : ReqPost (serializeTxWithCpi cPre metasR sgR ixR modId hCpiR) s1 kind
      poolR recR mktR ixSlice)
    (hPoolAt0 : (metasR[0]?).map TxAccMeta.key = some poolKey)
    (hRecAt1 : (metasR[1]?).map TxAccMeta.key = some rKey)
    (hOwnAt2 : (metasR[2]?).map TxAccMeta.key = some ownerKey) :
    let sR := serializeTxWithCpi cPre metasR sgR ixR modId hCpiR
    let c1 := commitTx cPre metasR sgR s1
    ProtectedInsReceipt c1 modId poolKey rKey ownerKey
      (sR.readU64 (recR.dataPtr + InsRecOff.shares)).toNat
      (sR.readU64 (ixSlice.ptr + 1)).toNat
      (cPre.slot + sR.readU64 (poolR.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat
      (reqCap sR kind poolR mktR ixSlice).toNat
      (sR.readU64 (recR.dataPtr + InsRecOff.lastDepositSlot)).toNat ∧
    AgaveAuto.AccountFrame cPre c1 (fun k => k = rKey) := by
  intro sR c1
  have valid := serializeTxWithCpi_valid_input_of_bounds cPre metasR sgR ixR modId hCpiR boundsR
  obtain ⟨_, count, rfl, rfl, rfl, rfl, _, rfl, nd0, nd1, nd2, _⟩ := valid.parseStrict4_ok Hreq.parsed
  have hLen4 : 4 ≤ metasR.length := by simpa only [txAccSpecs_length] using count
  have h0 : 0 < metasR.length := by omega
  have h1 : 1 < metasR.length := by omega
  have h2 : 2 < metasR.length := by omega
  have hK0 : (metasR[0]'h0).key = poolKey := by
    simpa only [List.getElem?_eq_getElem h0, Option.map_some, Option.some.injEq] using hPoolAt0
  have hK1 : (metasR[1]'h1).key = rKey := by
    simpa only [List.getElem?_eq_getElem h1, Option.map_some, Option.some.injEq] using hRecAt1
  have hK2 : (metasR[2]'h2).key = ownerKey := by
    simpa only [List.getElem?_eq_getElem h2, Option.map_some, Option.some.injEq] using hOwnAt2
  have hNd0 : ((txAccSpecs cPre metasR sgR)[0]'(by rw [txAccSpecs_length]
                                                   exact h0)).isDup = false := nd0
  have hNd1 : ((txAccSpecs cPre metasR sgR)[1]'(by rw [txAccSpecs_length]
                                                   exact h1)).isDup = false := nd1
  have hNd2 : ((txAccSpecs cPre metasR sgR)[2]'(by rw [txAccSpecs_length]
                                                   exact h2)).isDup = false := nd2
  obtain ⟨rec, a0, a1, hGet0, hGet1, hOwn0, hSz0, hMag0, hOwn1, hSz1, hMag1, _, _, _, _, hFr,
    hRecKey', _⟩ := ins_request_commit_effect boundsR hReqK
  have hRecEq : rec = rKey := Option.some.inj (hRecKey'.symm.trans hRecAt1)
  subst rec
  have hWrt : metaIsWritable metasR rKey = true := by
    have hw : (serializeTx cPre metasR sgR ixR modId).readU8
        (accPtr ACC_MEM_LO (txAccSpecs cPre metasR sgR) 1 + ABI.accIsWritableOffset) ≠ 0 := by
      simpa only [bne_iff_ne, serializeTxWithCpi_readU8] using Hreq.wRec
    exact hK1 ▸ (serializeTx_slot_info cPre metasR sgR ixR modId boundsR h1 hNd1).2.2.2.2.2.2.2.2.1.mp hw
  have hRoom49 : 49 ≤ sR.stackSp.toNat := by
    change 49 ≤ STACK_MEM_HI.toNat
    decide
  obtain ⟨p', r', o', m', sl', pid', hp', _, _, _, _, _, _, _, _, hEff⟩ :=
    ins_request_effect hRoom49 (Nat.le_refl _) hReqK
  have hInj := SvmStep.ok.inj (hp'.symm.trans Hreq.parsed)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := Prod.mk.injEq .. |>.mp hInj.1 |>.imp id
    (fun h => Prod.mk.injEq .. |>.mp h |>.imp id
      (fun h => Prod.mk.injEq .. |>.mp h |>.imp id
        (fun h => Prod.mk.injEq .. |>.mp h |>.imp id
          (fun h => Prod.mk.injEq .. |>.mp h))))
  let recV : AccountView := accPtr ACC_MEM_LO (txAccSpecs cPre metasR sgR) 1
  have hSp : SpanValid recV.dataPtr InsRecOff.size := Hreq.layRec
  obtain ⟨hTight, _, _⟩ := hEff hSp
  have hA1Sz : a1.data.size = 136 := hSz1.trans hSz0
  have hRecNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs cPre metasR sgR) 1)).toNat +
      a1.data.size < 2 ^ 64 := by
    have h2' := Hreq.layRec.2
    omega
  have rd64 (off : UInt64) (ho : off.toNat + 8 ≤ 136) :
      byteArrayReadU64 a1.data off.toNat = s1.readU64 (recV.dataPtr + off) := by
    have h := commitTx_slot_readU64 cPre metasR sgR s1 h1 hK1 hNd1 hWrt hGet1 off.toNat
      (by omega) (by omega)
    simpa only [UInt64.ofNat_toNat] using h
  have rdPk (off : UInt64) (ho : off.toNat + 32 ≤ 136) :
      byteArrayReadPubkey a1.data off.toNat = readPubkey s1 (recV.dataPtr + off) := by
    have h := commitTx_slot_readPubkey cPre metasR sgR s1 h1 hK1 hNd1 hWrt hGet1 off.toNat
      (by omega) hRecNW
    simpa only [UInt64.ofNat_toNat] using h
  have hDisjSub (off w : UInt64) (hHi : off.toNat + w.toNat ≤ 88) :
      Avoids (recV.dataPtr + off) w (inSpan (recV.dataPtr + InsRecOff.pendingWithdrawShares) 40) := by
    intro x hx hw
    have hdp : recV.dataPtr.toNat + 136 < 2 ^ 64 := Hreq.layRec.2
    have hOff : (recV.dataPtr + off).toNat = recV.dataPtr.toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    have hPnd : (recV.dataPtr + InsRecOff.pendingWithdrawShares).toNat = recV.dataPtr.toNat + 88 :=
      u64_add_toNat_noWrap (by
        have : InsRecOff.pendingWithdrawShares.toNat = 88 := rfl
        omega)
    unfold inSpan at hx hw
    have h40 : (40 : UInt64).toNat = 40 := rfl
    omega
  have hPoolPk : byteArrayReadPubkey a1.data InsRecOff.pool.toNat = poolKey := by
    rw [rdPk InsRecOff.pool (by decide)]
    have hKeep : readPubkey s1 (recV.dataPtr + InsRecOff.pool) =
        readPubkey sR (recV.dataPtr + InsRecOff.pool) :=
      readPubkey_outside_writes hTight
        (inAccMem_sub Hreq.layRec (off := InsRecOff.pool) (w := 32) (by decide))
        (hDisjSub InsRecOff.pool 32 (by decide))
    rw [hKeep, of_decide_eq_true Hreq.poolKey]
    have hInfo0 := serializeTx_slot_info cPre metasR sgR ixR modId boundsR h0 hNd0
    rw [serializeTxWithCpi_readPubkey]
    exact hInfo0.2.2.2.1.trans hK0
  have hOwnPk : byteArrayReadPubkey a1.data InsRecOff.owner.toNat = ownerKey := by
    rw [rdPk InsRecOff.owner (by decide)]
    have hKeep : readPubkey s1 (recV.dataPtr + InsRecOff.owner) =
        readPubkey sR (recV.dataPtr + InsRecOff.owner) :=
      readPubkey_outside_writes hTight
        (inAccMem_sub Hreq.layRec (off := InsRecOff.owner) (w := 32) (by decide))
        (hDisjSub InsRecOff.owner 32 (by decide))
    rw [hKeep, of_decide_eq_true Hreq.ownKey]
    have hInfo2 := serializeTx_slot_info cPre metasR sgR ixR modId boundsR h2 hNd2
    rw [serializeTxWithCpi_readPubkey]
    exact hInfo2.2.2.2.1.trans hK2
  have hLastDep : fieldNat a1 InsRecOff.lastDepositSlot =
      (sR.readU64 (recV.dataPtr + InsRecOff.lastDepositSlot)).toNat := by
    unfold fieldNat
    rw [rd64 InsRecOff.lastDepositSlot (by decide)]
    have hKeep := readU64_outside_writes hTight
      (inAccMem_sub Hreq.layRec (off := InsRecOff.lastDepositSlot) (w := 8) (by decide))
      (hDisjSub InsRecOff.lastDepositSlot 8 (by decide))
    exact congrArg UInt64.toNat hKeep
  refine ⟨⟨a1, hGet1, hOwn1.trans hOwn0, hSz1.trans hSz0, hMag1.trans hMag0, hPoolPk, hOwnPk,
    ?_, ?_, ?_, ?_, hLastDep⟩, hFr⟩
  · unfold fieldNat
    rw [rd64 InsRecOff.shares (by decide), hPostR.2.2.2.2.2.2]
  · unfold fieldNat
    rw [rd64 InsRecOff.pendingWithdrawShares (by decide), hPostR.2.1]
  · unfold fieldNat
    rw [rd64 InsRecOff.withdrawUnlockSlot (by decide), hPostR.2.2.2.1]
    rfl
  · unfold fieldNat
    rw [rd64 InsRecOff.exitCapPayout (by decide), hPostR.2.2.2.2.1]

/-- Discharge `DelayedReady` and exact serialized receipt reads on `serializeLinkedInsTx` directly
    from `ProtectedInsReceipt b.chain` — ZERO `InsCrossTxSync` assumption! -/
theorem withdraw_receipt_reads_and_ready {c : Chain} {metasW : List TxAccMeta} {sgW : List Pubkey}
    {ixW : ByteArray} {modId coreId poolKey rKey ownerKey : Pubkey}
    {sh req unlock xCap lastDep : Nat} {poolW : AccountView} {ixSlice : LeanSVM.ByteSlice}
    (boundsW : AgaveTxBounds c metasW sgW ixW)
    (hProt : ProtectedInsReceipt c modId poolKey rKey ownerKey sh req unlock xCap lastDep)
    (h1 : 1 < metasW.length) (hK1 : (metasW[1]'h1).key = rKey)
    (hNd1 : ((txAccSpecs c metasW sgW)[1]'(by rw [txAccSpecs_length]
                                              exact h1)).isDup = false)
    (hReqPos : 0 < req) (hReqU64 : req < 2 ^ 64) (hUnlU64 : unlock < 2 ^ 64)
    (hCapU64 : xCap < 2 ^ 64) (hMat : unlock ≤ c.slot.toNat)
    (hBurnLe : ((serializeLinkedInsTx c metasW sgW ixW modId coreId).readU64
      (ixSlice.ptr + 1)).toNat ≤ req) :
    let sW := serializeLinkedInsTx c metasW sgW ixW modId coreId
    let recW : AccountView := accPtr ACC_MEM_LO (txAccSpecs c metasW sgW) 1
    (sW.readU64 (recW.dataPtr + InsRecOff.pendingWithdrawShares)).toNat = req ∧
    (sW.readU64 (recW.dataPtr + InsRecOff.withdrawUnlockSlot)).toNat = unlock ∧
    (sW.readU64 (recW.dataPtr + InsRecOff.exitCapPayout)).toNat = xCap ∧
    DelayedReady sW poolW recW ixSlice := by
  intro sW recW
  obtain ⟨acct, hGet, _, hSz, _, _, _, _, hP, hU, hC, _⟩ := hProt
  have h136 : InsRecOff.size.toNat = 136 := rfl
  have hGet1 : c.accts (metasW[1]'h1).key = some acct := hK1.symm ▸ hGet
  have rd (off : UInt64) (ho : off.toNat + 8 ≤ 136) :
      (sW.readU64 (recW.dataPtr + off)).toNat = fieldNat acct off := by
    rw [serializeLinkedInsTx_readU64]
    have h := ChainLiveness.serializeTx_slot_readU64_at c metasW sgW ixW modId boundsW h1 hNd1
      hGet1 off (by omega)
    exact congrArg UInt64.toNat h
  have hPend : (sW.readU64 (recW.dataPtr + InsRecOff.pendingWithdrawShares)).toNat = req :=
    (rd InsRecOff.pendingWithdrawShares (by decide)).trans hP
  have hUnl : (sW.readU64 (recW.dataPtr + InsRecOff.withdrawUnlockSlot)).toNat = unlock :=
    (rd InsRecOff.withdrawUnlockSlot (by decide)).trans hU
  have hCap : (sW.readU64 (recW.dataPtr + InsRecOff.exitCapPayout)).toNat = xCap :=
    (rd InsRecOff.exitCapPayout (by decide)).trans hC
  have _ := hReqU64
  have _ := hUnlU64
  have _ := hCapU64
  refine ⟨hPend, hUnl, hCap, fun _ => ⟨?_, ?_, ?_⟩⟩
  · have h0 : (0 : UInt64).toNat = 0 := rfl
    exact UInt64.lt_iff_toNat_lt.mpr (by omega)
  · apply UInt64.le_iff_toNat_le.mpr
    rw [hPend]
    exact hBurnLe
  · rw [serializeLinkedInsTx_slot]
    exact UInt64.le_iff_toNat_le.mpr (by omega)

/-- Reverse lookup through `AgaveAuto.AccountFrame` for any non-empty clean account. -/
theorem accountFrame_rev_data {cPre cPost : Chain} {dirty : Pubkey → Prop} {k : Pubkey}
    {aPost : ChainAcct} (hFr : AgaveAuto.AccountFrame cPre cPost dirty) (hClean : ¬ dirty k)
    (hPost : cPost.accts k = some aPost) (hSzPos : 0 < aPost.data.size) :
    ∃ aPre, cPre.accts k = some aPre ∧ aPre.data = aPost.data := by
  cases hPre : cPre.accts k with
  | none =>
    have h0 := (hFr.absent k hClean hPre aPost hPost).2
    omega
  | some aPre =>
    obtain ⟨a', hGet', _, hData', _⟩ := hFr.present k aPre hClean hPre
    have hEq : aPost = a' := Option.some.inj (hPost.symm.trans hGet')
    exact ⟨aPre, rfl, hData'.symm.trans (congrArg ChainAcct.data hEq.symm)⟩

#print axioms accountFrame_rev_data
#print axioms ins_withdraw_dispatch_end_to_end
#print axioms commit_request_protected_receipt
#print axioms withdraw_receipt_reads_and_ready

end Percolator.Verify.TypedInsDelayedExitBridge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsDelayedExitBridge."
