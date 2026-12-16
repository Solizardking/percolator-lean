import Percolator.Verify.AbstractEntrypointDispatchA
/-! Entry-point lifts of the oracle adapter, oracle AMM, vault withdrawal and reward claim handler proofs. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractEntrypointDispatch
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.WireAuto Percolator
open LeanSVM.AccountView OracleAdapter TypedAccounts
open OracleAdapter in
theorem oracle_adapter_crank_sound (input : Ptr) (s s' : SvmState) (opcode : OpcodeInput 1 input s)
    (h : OracleAdapter.entrypoint input s = (0, s')) :
    ∃ n adp ix progId mkt feed orac perc aData curSlot curTs s1 feedType flags,
    Input.parseIxOnly input s = .ok (n, adp, ix, progId) s ∧ nextCursor adp s = .ok mkt s ∧ nextCursor mkt s =
    .ok feed s ∧ nextCursor feed s = .ok orac s ∧ nextCursor orac s = .ok perc s ∧ aData = dataPtr adp ∧
    readPubkey s (keyPtr perc) = readPubkey s (aData + AdpOff.percProg) ∧ readPubkey s (keyPtr mkt) =
    readPubkey s (aData + AdpOff.market) ∧ getClockSlotAndTs s = .ok (curSlot, curTs) s1 ∧ feedType =
    s1.readU8 (aData + AdpOff.feedType) ∧ flags = s1.readU8 (aData + AdpOff.flags) ∧ (feedType = FEED_PYTH_V2 →
    (flags &&& FLAG_PIN_FID) ≠ 0 → readPubkey s1 (dataPtr feed + PythOff.feedId) =
    readPubkey s1 (aData + AdpOff.feedId)) := by
  have run := (entry_opcode_iff .oracle_adapter opcode (by rfl)).mp h
  exact TypedOracleAdapterSpecs.oracleAdapter_crank_respects_pin_and_auth input s s' run
open OracleAdapter in
theorem oracle_adapter_init_sound (input : Ptr) (s s' : SvmState) (opcode : OpcodeInput 0 input s)
    (h : OracleAdapter.entrypoint input s = (0, s')) :
    ∃ (n : UInt64) (adp : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (admin perc mkt : AccountView) (aData : Ptr) (feedType : UInt8),
    Input.parseIxOnly input s = .ok (n, adp, ix, progId) s ∧ nextCursor adp s = .ok admin s ∧ nextCursor admin s =
    .ok perc s ∧ nextCursor perc s = .ok mkt s ∧ aData = dataPtr adp ∧ feedType = s.readU8 (ix.ptr + 2) ∧
    (SpanValid aData AdpOff.hybridSize → spansDisjoint aData AdpOff.hybridSize (keyPtr perc) 32 →
    spansDisjoint aData AdpOff.hybridSize (keyPtr mkt) 32 → spansDisjoint aData AdpOff.hybridSize (ix.ptr + 28) 32 →
    (keyPtr perc).toNat + 32 ≤ 2 ^ 64 → (keyPtr mkt).toNat + 32 ≤ 2 ^ 64 → (ix.ptr + 28).toNat + 32 ≤ 2 ^ 64 →
    s'.readU32 (aData + AdpOff.magic) = MAGIC_ADAPTER ∧ s'.readU8 (aData + AdpOff.feedType) = feedType ∧
    readPubkey s' (aData + AdpOff.percProg) = readPubkey s (keyPtr perc) ∧ readPubkey s' (aData + AdpOff.market) =
    readPubkey s (keyPtr mkt) ∧ ((s'.readU8 (aData + AdpOff.flags) &&& FLAG_PIN_FID) ≠ 0 →
    readPubkey s' (aData + AdpOff.feedId) = readPubkey s (ix.ptr + 28))) := by
  have run := (entry_opcode_iff .oracle_adapter opcode (by rfl)).mp h
  exact TypedOracleAdapterSpecs.oracleAdapter_init_pins_feed_and_market input s s' run
open OracleAmmMatcher LeanSVM.AccountView in
theorem oracle_amm_quote_sound {input : Ptr} {s s' : SvmState} (opcode : OpcodeInput 2 input s)
    (h : OracleAmmMatcher.entrypoint input s = (0, s')) :
    ∃ (ctx feedAcc lpPfl : AccountView) (ix : LeanSVM.ByteSlice) (progId d : Ptr) (reqSeq maxQty :
    UInt64), Input.parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, feedAcc, lpPfl, ix, progId) s ∧ d = dataPtr
    ctx ∧ reqSeq = s.readU64 (ix.ptr + 24) ∧ maxQty = s.readU64 (ix.ptr + 32 + 16) ∧ s.readU32 (d + AmmOff.magic)
    = MAGIC_MRET ∧ readPubkey s (keyPtr lpPfl) = readPubkey s (d + AmmOff.lpPfl) ∧ (SpanValid d AmmOff.size →
    s'.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧ s'.readU32 (d + AmmOff.status) = 0 ∧ s'.readU64 (d + AmmOff.seq) =
    reqSeq ∧ s'.readU64 (d + AmmOff.quotesBase + 8) ≤ maxQty ∧ ∃ (s0 s1 : SvmState) (mSlot nAllowed : UInt64)
    (ft : UInt8) (pin : Bool) (maxAge curSlot curTs price conf : UInt64), nAllowed = (s.readU8 (d +
    AmmOff.allowedCount)).toUInt64 ∧ 1 ≤ nAllowed.toNat ∧ nAllowed ≤ MAX_LEGS ∧ mSlot < nAllowed ∧
    parseOracleFeed feedAcc (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedAccount) (d +
    AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedOwner) (d + AmmOff.slotsBase + mSlot *
    AmmOff.slotStride + AmmSlotOff.feedId) ft pin false maxAge curSlot curTs s0 = .ok (price, conf) s1 ∧ readPubkey s0
    (keyPtr feedAcc) = readPubkey s0 (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedAccount) ∧
    readPubkey s0 (ownerPtr feedAcc) = readPubkey s0 (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride +
    AmmSlotOff.feedOwner)) := by
  have run := (entry_opcode_iff .oracle_amm_matcher opcode (by rfl)).mp h
  exact TypedOracleAmmSpecs.oracleAmm_match_bounds_and_return_header run
open PercolatorVault AbstractVaultWithdrawFull AbstractVaultWithdrawFinal AbstractVaultWithdrawExists
  AbstractVaultWithdrawCpi AbstractReduceOnlySeq LeanSVM.Verify.MathSpecs in
theorem vault_request_delayed_exists (input : Ptr) (r : ReqAccs) (mkts : List AccountView) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) (s : SvmState) (_hDelay : s.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) > 0)
    (hdr : ReqHdr (11 - 6 + UInt64.ofNat mkts.length) input r ix progId s) (room : StackRoom s 400)
    (align : s.stackSp.toNat % 8 = 0) (lay : ReqLay r ix mkts) (rh : ReqHyp r ix s)
    (fh : FreshHypN r.vault r.vaultPfl r.percProg r.percProg mkts s.slot 2 s) (opcode : OpcodeInput 5 input s) :
    ∃ s1, PercolatorVault.entrypoint input s = (0, s1) ∧ ReqPost r ix s s1 := by
  obtain ⟨t, run, post⟩ := AbstractVaultWithdrawFull.handleRequestWithdrawVault_delayed_exists
    input r mkts ix progId s _hDelay hdr room align lay rh fh
  exact ⟨t, (entry_opcode_iff .percolator_vault opcode (by rfl)).mpr run, post⟩
open PercolatorVault AbstractVaultWithdrawFull AbstractVaultWithdrawFinal AbstractVaultWithdrawExists
  AbstractVaultWithdrawCpi AbstractReduceOnlySeq LeanSVM.Verify.MathSpecs in
theorem vault_withdraw_delayed_exists {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hDelay : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0)
    (hPendPos : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0)
    (hBurnLe : s.readU64 (ix.ptr + 1) ≤ s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares))
    (hMatured : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ s.slot)
    (safe : WithdrawSafety a mkts nAccounts s) (hdr : HdrN nAccounts input a ix progId s) (room : StackRoom s 2000)
    (align : s.stackSp.toNat % 8 = 0) (layT : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s) (h : B1HypFull a ix s) (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (C : 0 < (payoutOfFull a ix s).toNat → PayContractTrail a mkts (payoutOfFull a ix s) s)
    (opcode : OpcodeInput 3 input s) :
    ∃ v, PercolatorVault.entrypoint input s = (0, v) ∧
      WithdrawPostFull a ix s v (fun x => Wall a x ∨ CpiFoot s (WViews a mkts) x) ∧
      payoutOfFull a ix s =
        (let live := payoutOf a ix s
         let capLim := UInt64.ofNat (floorMulDiv (s.readU64 (ix.ptr + 1)).toNat
           (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)).toNat
           (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat)
         if live ≤ capLim then live else capLim) ∧
      (s.readU64 (ix.ptr + 1) = s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) →
        payoutOfFull a ix s =
          (let live := payoutOf a ix s
           let exitCap := s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)
           if live ≤ exitCap then live else exitCap) ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) = 0) := by
  obtain ⟨t, run, post⟩ := AbstractVaultWithdrawFull.handleWithdrawVault_delayed_exists
    input a mkts ix progId s hDelay hPendPos hBurnLe hMatured safe hdr room align layT nh fh h BH PH C
  exact ⟨t, (entry_opcode_iff .percolator_vault opcode (by rfl)).mpr run, post⟩
open AbstractRewardClaimTail AbstractRewardClaimExists RewardModule LeanSVM.Verify.MathSpecs
  LeanSVM.Verify.SplTransport in
theorem reward_claim_payment_exists {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    {cfg ep rc bd au qv dt qm tp : AccountView} (valid : ValidSerializedInput s ACC_MEM_LO accs ixLen)
    (len : 9 ≤ accs.length) (h0 : cfg = accPtr ACC_MEM_LO accs 0) (h1 : ep = accPtr ACC_MEM_LO accs 1)
    (h2 : rc = accPtr ACC_MEM_LO accs 2) (h3 : bd = accPtr ACC_MEM_LO accs 3) (h4 : au = accPtr ACC_MEM_LO accs 4)
    (h5 : qv = accPtr ACC_MEM_LO accs 5) (h6 : dt = accPtr ACC_MEM_LO accs 6) (h7 : qm = accPtr ACC_MEM_LO accs 7)
    (h8 : tp = accPtr ACC_MEM_LO accs 8)
    (G : ClaimGuards s (UInt64.ofNat accs.length) cfg ep rc bd au qv dt qm tp (afterAccsPtr ACC_MEM_LO accs + 8 +
    ixLen)) (room : StackRoom s 457)
    (lam : (s.readU64 (bd + ABI.accLamportsOffset)).toNat + (s.readU64 (rc + ABI.accLamportsOffset)).toNat < 2 ^ 64)
    (sw0 : ¬ (0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat ∧ 0 < (s.readU64 (ep.dataPtr +
    EpochOff.totalBids)).toNat) → SweepIn s cfg ep (s.readU64 (ep.dataPtr + EpochOff.totalBids)) (s.readU64 (rc.dataPtr
    + BidOff.amount)) 0)
    (fit : 0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat → 0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
    → (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat + (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64
    ∧ floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
    (s.readU64 (ep.dataPtr + EpochOff.totalBids) + s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64)
    (swPos : ∀ r : UInt64, 0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat → 0 < (s.readU64 (ep.dataPtr +
    EpochOff.totalBids)).toNat → r.toNat = floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat (s.readU64
    (rc.dataPtr + BidOff.amount)).toNat (s.readU64 (ep.dataPtr + EpochOff.totalBids) + s.readU64 (ep.dataPtr +
    EpochOff.virtBids)).toNat → SweepIn s cfg ep (s.readU64 (ep.dataPtr + EpochOff.totalBids)) (s.readU64 (rc.dataPtr +
    BidOff.amount)) r)
    (pos : ∀ r : UInt64, 0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat → 0 < (s.readU64 (ep.dataPtr +
    EpochOff.totalBids)).toNat → r.toNat = floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat (s.readU64
    (rc.dataPtr + BidOff.amount)).toNat (s.readU64 (ep.dataPtr + EpochOff.totalBids) + s.readU64 (ep.dataPtr +
    EpochOff.virtBids)).toNat → 0 < r.toNat → PosIn s cfg ep au qv dt qm tp r) (opcode : OpcodeInput 4 ACC_MEM_LO s) :
    ∃ u, RewardModule.entrypoint ACC_MEM_LO s = (0, u) ∧ ClaimPost cfg ep rc bd qv dt s u := by
  obtain ⟨u, run, post⟩ := AbstractRewardClaimTail.handleClaimQuote_exists
    valid len h0 h1 h2 h3 h4 h5 h6 h7 h8 G room lam sw0 fit swPos pos
  exact ⟨u, (entry_opcode_iff .reward_module opcode (by rfl)).mpr run, post⟩
end Percolator.Verify.AbstractEntrypointDispatch
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractEntrypointDispatch."
