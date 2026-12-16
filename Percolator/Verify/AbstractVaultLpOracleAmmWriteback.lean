import Percolator.Verify.AbstractVaultLpOracleAmmMarshal

/-!
End-to-end compiled `OracleAmmMatcher.handleOracleAmmQuote` CPI writeback into
`Core.handleTradeWithMatcher`'s `settlePre` state (Issues #131, #150, Astra 6.3 P0 fix).

Uses Agave-marshaling `oracleAmmCpiHandler` (`marshalCpiCalleeState` + `handleOracleAmmQuote` +
`commitCpiCalleeWritable`), `handleTradeWithMatcher_factor`, `matcherFront_wire`,
`sysInvokeSignedC_ok0_elim`, `oracleAmm_ctxBind`, and `oracleAmm_writeback_byte` to **derive**
`cs0`, `tQuote`, exact 32-byte writeback into `settlePre`, AND exact `ctxAcc`/`lpPfl` key & span
binding — ZERO assumed `hAgree`, `hAmmCtx`, or `CpiPolicyAgave` hypotheses!
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpOracleAmmWriteback

open LeanSVM LeanSVM.Verify
open Percolator.Core.TradeAndLiqOps Percolator.OracleAmmMatcher
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractReduceOnlyMatcherFront
open Percolator.Verify.AbstractVaultLpOracleAmmFront
open Percolator.Verify.AbstractVaultLpOracleAmmHandler Percolator.Verify.AbstractVaultLpOracleAmmMarshal

/-- Real Agave-marshaling CPI writeback theorem for Core Op 23 + compiled `handleOracleAmmQuote`:
derives `cs0`, `tQuote`, exact 32-byte writeback into `settlePre`, and exact `ctxAcc`/`lpPfl` key
and span binding directly from `sysInvokeSignedC` — ZERO assumed `hAgree` or `hAmmCtx`! -/
theorem oracleMatcherCpi_writeback32 {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {slot ts : UInt64} {post : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hLen : 6 ≤ metas.length)
    (hLen5Max : ((mkCanonBundle (progId := pid) hB hLen).acct 5).data.size ≤
      MAX_ACCOUNT_DATA_LEN.toNat)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix pid
        (oracleAmmCpiHandler ((mkCanonBundle (progId := pid) hB hLen).key 4) slot ts)) =
      .ok () post) :
    let bC := mkCanonBundle (progId := pid) hB hLen
    ∃ (f : MatcherFront) (sM sC settlePre cs0 tQuote : SvmState),
      let inv := decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
        sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
      let cs := { cs0 with slot := slot, unixTimestamp := ts }
      matcherFront ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix pid
          (oracleAmmCpiHandler (bC.key 4) slot ts)) = .ok f sM ∧
      sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC ∧
      marshalCpiCalleeState (bC.key 4) sM.mem inv = some cs0 ∧
      handleOracleAmmQuote ACC_MEM_LO cs = .ok () tQuote ∧
      matcherBackSetup f sC = .ok () settlePre ∧
      settleMatcherOffersLoop (bC.dataPtr 0) (bC.dataPtr 1) (bC.dataPtr 3) f.ctxBuf 0 settlePre =
        .ok () post ∧
      f.k = (TxBuilderAuto.byteArrayReadU8 ix 1).toUInt64 ∧
      1 ≤ f.k.toNat ∧ f.k.toNat ≤ 8 ∧
      settlePre.readU64 (f.ctxBuf + 16) = bC.dataPtr 5 ∧
      settlePre.readU64 (f.ctxBuf + 24) = f.k ∧
      (∀ (ctxAcc feedAcc lpPfl : AccountView) (ix' : LeanSVM.ByteSlice) (progId : Ptr),
        Input.parseStrict3 ACC_MEM_LO PErr.aliasedAccounts cs =
          .ok (ctxAcc, feedAcc, lpPfl, ix', progId) cs →
        ctxAcc.dataPtr = AccountView.dataPtr (ACC_MEM_LO + 8) ∧
        SpanValid ctxAcc.dataPtr AmmOff.size ∧
        readPubkey cs (AccountView.keyPtr ctxAcc) = bC.key 5 ∧
        readPubkey cs (AccountView.keyPtr lpPfl) = bC.key 3) ∧
      ∀ off : UInt64, off.toNat < 32 →
        settlePre.readU8 (bC.dataPtr 5 + off) =
          tQuote.readU8 (AccountView.dataPtr (ACC_MEM_LO + 8) + off) := by
  rw [handleTradeWithMatcher_factor] at hRun
  obtain ⟨f, sM, hFront, hRun1⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rc, sC, hSys, hRun2⟩ := (bind_ok_iff ..).mp hRun1
  obtain ⟨_, sReq, hReq, hRun3⟩ := (bind_ok_iff ..).mp hRun2
  obtain ⟨hRc0, hEqReq⟩ := (require_ok_iff ..).mp hReq
  cases beq_iff_eq.mp hRc0
  rw [hEqReq] at hRun3
  obtain ⟨_, sV, hVal, hRun4⟩ := (bind_ok_iff ..).mp hRun3
  rw [validateMatcherHeader_pure hVal] at hRun4
  obtain ⟨_, settlePre, hBack, hLoop⟩ := (bind_ok_iff ..).mp hRun4
  obtain ⟨hCpiM, hSp80, hSpHi, hCtxHi, hFd, hFt, hFlp, hFmc, hFk, hKLo, hKHi, _,
    _, hW21, hWTag, hProg, hMptr, hMlen, hM0Key, hM0W, hI0Key, hI0Lam, hI0Len, hI0Data, hI0Own,
    hM12RO, hSz32, hOwn32, h5NW, h5Abv, hK4Eq, hK5Eq, hK3Eq⟩ := matcherFront_wire hB hLen hFront
  obtain ⟨_, _, hPriv, proposedMem, hHandler, hSpC, _, _, _, hMemC, _, _⟩ :=
    sysInvokeSignedC_ok0_elim f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM sC hSys
  rw [hCpiM] at hHandler
  let inv := decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
    sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
  have hPK : inv.progKeyPtr = AccountView.keyPtr ((mkCanonBundle (progId := pid) hB hLen).slotPtr 4) := hProg
  have hIsProg : isProgInvBool ((mkCanonBundle (progId := pid) hB hLen).key 4) sM.mem inv = true := by
    rw [isProgInvBool_eq_true_iff, isProgInv, hPK]
    exact ⟨congrArg Pubkey.w0 hK4Eq, congrArg Pubkey.w1 hK4Eq,
      congrArg Pubkey.w2 hK4Eq, congrArg Pubkey.w3 hK4Eq⟩
  obtain ⟨cs0, tQuote, hMarshal, hAmmRun, hPropEq⟩ : ∃ cs0 tQuote,
      marshalCpiCalleeState ((mkCanonBundle (progId := pid) hB hLen).key 4) sM.mem inv = some cs0 ∧
      handleOracleAmmQuote ACC_MEM_LO { cs0 with slot := slot, unixTimestamp := ts } = .ok () tQuote ∧
      proposedMem = fun x =>
        if oracleAmmWriteAllowed sM.mem inv x then commitCpiCalleeWritable sM.mem inv tQuote x
        else sM.mem x := by
    change oracleAmmCpiHandler ((mkCanonBundle (progId := pid) hB hLen).key 4) slot ts sM.mem inv =
      (0, proposedMem) at hHandler
    unfold oracleAmmCpiHandler at hHandler
    simp only [hIsProg, ↓reduceIte] at hHandler
    split at hHandler
    · exact absurd (Prod.mk.inj hHandler).1 (by decide)
    · rename_i cs0 hM
      split at hHandler
      · rename_i tQuote hQ
        exact ⟨cs0, tQuote, hM, hQ, (Prod.mk.inj hHandler).2.symm⟩
      · have hE0 := (Prod.mk.inj hHandler).1
        split at hE0
        · exact absurd hE0 (by decide)
        · rename_i hNe
          exact absurd (beq_iff_eq.mpr hE0) hNe
  let cs : SvmState := { cs0 with slot := slot, unixTimestamp := ts }
  have hvCs : ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs sM.mem inv) inv.dataLen :=
    { marshalCpiCalleeState_valid_input hMarshal with }
  obtain ⟨hMarBnd, _, _, _, _, _⟩ := marshalCpiCalleeState_fields hMarshal
  cases hRes : resolveCpiInfos sM.mem inv with
  | none =>
    simp only [CpiCalleeMarshalBounds, hRes] at hMarBnd
  | some resolved =>
    have hResLen : resolved.length = inv.metasLen.toNat := resolveCpiInfos_length hRes
    have hSpLen : (cpiCalleeAccSpecs sM.mem inv).length = resolved.length := cpiCalleeAccSpecs_length hRes
    unfold handleOracleAmmQuote at hAmmRun
    obtain ⟨_, _, hP0, _⟩ := (bind_ok_iff ..).mp hAmmRun
    obtain ⟨_, hGe3, _, _, _, _, _, hNd0, _, _⟩ := hvCs.parseStrict3_ok hP0
    have hMP : inv.metasPtr = f.wire.1 + 40 := hMptr
    have hML : inv.metasLen = f.wire.2.2 := hMlen
    have hW3 : f.wire.2.2 = 3 := hWTag.resolve_left fun h1 => by
      rw [hSpLen, hResLen, hML, h1] at hGe3
      exact absurd hGe3 (by decide)
    obtain ⟨hM1W, hM2W, hM2K⟩ := hM12RO hW3
    let info0 : CpiAccountInfo :=
      { infoPtr := f.wire.2.1,
        keyPtr := AccountView.keyPtr ((mkCanonBundle (progId := pid) hB hLen).slotPtr 5),
        lamportsPtr := (mkCanonBundle (progId := pid) hB hLen).slotPtr 5 + ABI.accLamportsOffset,
        dataLen := UInt64.ofNat ((mkCanonBundle (progId := pid) hB hLen).acct 5).data.size,
        dataPtr := (mkCanonBundle (progId := pid) hB hLen).dataPtr 5,
        ownerPtr := AccountView.ownerPtr ((mkCanonBundle (progId := pid) hB hLen).slotPtr 5),
        isSigner := sM.mem (f.wire.2.1 + 48) != 0, isWritable := sM.mem (f.wire.2.1 + 49) != 0 }
    have hInfosEq : inv.infos = info0 :: decodeCpiInfos sM.mem (f.wire.2.1 + 56) 2 := by
      simp only [inv, decodeCpiInvocation, hW3, UInt64.reduceToNat, decodeCpiInfos,
        memReadU64_eq_readU64, hI0Key, hI0Lam, hI0Len, hI0Data, hI0Own, info0]
    have hMetas3 : decodeCpiMetas sM.mem inv.metasPtr inv.metasLen.toNat =
        [{ pubkeyPtr := info0.keyPtr, isWritable := true, isSigner := sM.mem (f.wire.1 + 49) != 0 },
         { pubkeyPtr := sM.readU64 (f.wire.1 + 56), isWritable := false,
           isSigner := sM.mem (f.wire.1 + 65) != 0 },
         { pubkeyPtr := AccountView.keyPtr ((mkCanonBundle (progId := pid) hB hLen).slotPtr 3),
           isWritable := false, isSigner := sM.mem (f.wire.1 + 81) != 0 }] := by
      rw [hMP, hML, hW3]
      simp only [u64_add_assoc, UInt64.reduceAdd] at hM0W hM1W hM2W
      simp only [UInt64.reduceToNat, decodeCpiMetas, u64_add_assoc, UInt64.reduceAdd,
        memReadU64_eq_readU64, hM0Key, hM0W, hM1W, hM2W, hM2K]
      rfl
    have hRL3 : resolved.length = 3 := by
      rw [hResLen, hML, hW3]
      rfl
    obtain ⟨hAllows, hRes0⟩ := cpiMeta0_resolved hPriv hInfosEq hMetas3 hRes (by omega)
    have hBackW := matcherBackSetup_above_stack_mem (hSpC ▸ hSp80) (hSpC ▸ hSpHi) hCtxHi hBack
    exact ⟨f, sM, sC, settlePre, cs0, tQuote, hFront, hSys, hMarshal, hAmmRun, hBack,
      hFd ▸ hFt ▸ hFlp ▸ hLoop, hFk, hKLo, hKHi, hBackW.2.1.trans hFmc, hBackW.2.2,
      fun _ _ _ _ _ hP => oracleAmm_ctxBind hvCs hRes hMetas3 hK5Eq hK3Eq hP,
      fun off hOff => oracleAmm_writeback_byte hBackW.1 hMemC hPropEq
        (hInfosEq ▸ List.Mem.head _) rfl rfl rfl hAllows (hPK ▸ hOwn32)
        hRes hRL3 hRes0 hNd0 hMetas3 rfl rfl hSz32 hLen5Max h5NW h5Abv hOff⟩

#print axioms oracleMatcherCpi_writeback32

end Percolator.Verify.AbstractVaultLpOracleAmmWriteback

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpOracleAmmWriteback."
