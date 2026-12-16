import Percolator.Verify.TypedGenesisViewBacking
import Percolator.Verify.AbstractInsDelayedCompose
import Percolator.Verify.AbstractWithdrawOpenMultiLeg

/-!
# Genesis-Backed Non-Flat Exits (Issue #136)

Discharges DEX/vault/SPL backing premises from clean `InitDex` genesis and `VaultScopedTrace`
for all non-flat exit headlines:
1. Open multi-leg portfolio: `op7_withdraw_open_multiLeg_from_genesis`
2. Insurance/buffer receipts: `handleWithdraw_end_to_end_from_genesis` and
   `ins_delayed_request_and_withdraw_from_genesis`
3. Vault LP delayed open-portfolio exit: `vault_withdraw_delayed_dispatch_general_from_genesis`
-/

namespace Percolator.Verify.AbstractGenesisNonFlatExits

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WireAuto.CpiBufAuto Percolator Percolator.InsuranceModule
open Percolator.PercolatorVault Percolator.Core.Kernels.Specs Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractCoreCpiDischarge Percolator.Verify.AbstractInsWithdrawExists
open Percolator.Verify.AbstractInsRequestCloseExists Percolator.Verify.AbstractInsDelayedCompose
open Percolator.Verify.AbstractWithdrawOpenMultiLeg Percolator.Verify.TypedGenesisNonFlatBacking
open Percolator.Verify.TypedGenesisViewBacking Percolator.Verify.AbstractVaultWithdrawExists
open Percolator.Verify.AbstractVaultWithdrawCpi Percolator.Verify.AbstractVaultWithdrawFinal
open Percolator.Verify.AbstractVaultWithdrawFull Percolator.Verify.AbstractVaultOpenTrailBase
open Percolator.Verify.AbstractVaultOpenTrailAccess Percolator.Verify.AbstractVaultOpenTrailFinal

/-- Shared compiled postcondition for `handleWithdraw` on insurance/buffer pools. -/
abbrev InsWdPost (kind : UInt8) (input : Ptr) (pool rec mkt dest vault : AccountView)
    (ix : LeanSVM.ByteSlice) (ins : UInt64) (s sPost : SvmState) : Prop :=
  handleWithdraw input s = .ok () sPost ∧
  sPost.readU64 (pool.dataPtr + InsPoolOff.totalShares) =
    s.readU64 (pool.dataPtr + InsPoolOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
  sPost.readU64 (rec.dataPtr + InsRecOff.shares) =
    s.readU64 (rec.dataPtr + InsRecOff.shares) - s.readU64 (ix.ptr + 1) ∧
  (0 < wdPayNat s ix pool.dataPtr rec.dataPtr ins → ∃ payout : UInt64,
    payout.toNat = wdPayNat s ix pool.dataPtr rec.dataPtr ins ∧
    splBalance sPost dest = splBalance s dest + payout ∧ splBalance sPost vault = splBalance s vault - payout ∧
    sPost.readU64 (mkt.dataPtr + poolCashOff kind) = s.readU64 (mkt.dataPtr + poolCashOff kind) - payout)

section GenesisExits
variable (w : TypedWorld) {c0 c1 cN : AccountDb} {signers : List Pubkey} {mintKey0 payer : Pubkey}
  (genesis : AbstractGenesisReachable.CleanGenesis w c0 mintKey0 payer)
  (step : AbstractGenesisReachable.InitDexStep w c0 signers mintKey0 payer c1)
  {trace : w.AgaveTrace c1 cN} (scope : VaultScopedTrace w trace)
include genesis step scope

/-- Open multi-leg Op 7 withdrawal with DEX/vault/SPL backing discharged from clean `InitDex` genesis. -/
theorem op7_withdraw_open_multiLeg_from_genesis (pflKey ownerKey destKey mintKey tokKey : Pubkey)
    (trailKeys : List Pubkey) (d f dst mnt vlt : ChainAcct) (mktAcct : Nat → ChainAcct) (ix : ByteArray)
    (amount : UInt64)
    (bounds : AgaveTxBounds cN (withdrawMultiMetas w.dexKey pflKey ownerKey destKey mintKey
      w.vaultKey tokKey trailKeys) [ownerKey] ix)
    (distinct : (w.dexKey :: pflKey :: ownerKey :: destKey :: mintKey :: w.vaultKey :: tokKey :: trailKeys).Nodup)
    (hd : cN.accts w.dexKey = some d) (hf : cN.accts pflKey = some f) (hdst : cN.accts destKey = some dst)
    (hmnt : cN.accts mintKey = some mnt) (hvlt : cN.accts w.vaultKey = some vlt)
    (hmkt : ∀ r (hr : r < trailKeys.length), cN.accts trailKeys[r] = some (mktAcct r))
    (ixOp : byteArrayRead ix 0 = IxOp.withdrawCollateral) (ixLen : 9 ≤ ix.size) (ixAmt : byteArrayReadU64 ix 1 = amount)
    (amtPos : 0 < amount.toNat) (pflLive : IsPflAcct w.progId f)
    (mktOwn : ∀ r, r < trailKeys.length → (mktAcct r).owner = w.progId)
    (mktSz : ∀ r, r < trailKeys.length → (mktAcct r).data.size = Market.size.toNat)
    (mktMagic : ∀ r, r < trailKeys.length → (mktOf (mktAcct r)).magic = MAGIC_MARKET)
    (hk1 : 1 ≤ trailKeys.length) (hk8 : trailKeys.length ≤ 8)
    (linked : (pflOf f).dex = w.dexKey ∧ (pflOf f).owner = ownerKey) (tokId : tokKey = splTokenProgId)
    (dexMint : (dexOf d).quoteMint = mintKey)
    (openLegs : ∀ i : Fin 8, let l := portfolioLayout.readSlotBytes f.data i.val
      l.active = 0 ∨ l.side = SIDE_FLAT ∨ ∃ r : Fin trailKeys.length, let M := mktOf (mktAcct r.val)
      l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT ∧ l.market = trailKeys[r.val] ∧ l.lastRefreshSlot = cN.slot ∧
      l.bankruptMark = 0 ∧ l.cachedMm.toNat ≤ l.lockedMm.toNat ∧ l.cachedMm.toNat = newMarginNat l M M.mmBps ∧
      l.cachedIm.toNat = newMarginNat l M M.imBps ∧ l.entryK = (if l.side = SIDE_LONG then M.kLong else M.kShort) ∧
      (M.lastOracleSlot ≠ cN.slot ∨ l.postOracle = 1) ∧ 0 < l.rawBasis.toNat ∧ LiveMarginFits l M ∧
      (if cN.slot ≥ M.lastOracleSlot then cN.slot - M.lastOracleSlot else 0) ≤ M.maxStaleness ∧
      M.status = STATUS_ACTIVE)
    (capGe : amount.toNat ≤ (pflOf f).capital.toNat)
    (noOv : ((pflOf f).capital.toNat - amount.toNat) + (pflOf f).totalLockedMm.toNat < 2 ^ 64)
    (imOk : (pflOf f).totalIm.toNat ≤ ((pflOf f).capital.toNat - amount.toNat) + (pflOf f).totalLockedMm.toNat)
    (splOwn : mnt.owner = splTokenProgId ∧ dst.owner = splTokenProgId)
    (splSz : mnt.data.size = 82 ∧ dst.data.size = 165) (mintInit : byteArrayRead mnt.data 45 = 1)
    (mintDec : byteArrayRead mnt.data 44 = (dexOf d).decimals) (destSt : byteArrayRead dst.data 108 = 1)
    (destMint : byteArrayReadPubkey dst.data 0 = mintKey) (vaultNN : byteArrayReadU32 vlt.data 109 = 0)
    (destNN : byteArrayReadU32 dst.data 109 = 0) (splNoOv : dst.splAmount.toNat + amount.toNat < 2 ^ 64)
    (pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT w.dexKey (dexOf d).vaultBump)
      (pubkeyToBytes w.progId) = pubkeyToBytes w.vaultKey) (offCurve : ConcreteIsOffCurvePda w.vaultKey) :
    let ms := withdrawMultiMetas w.dexKey pflKey ownerKey destKey mintKey w.vaultKey tokKey trailKeys
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx cN ms [ownerKey] ix w.progId) = .ok () t ∧
    Core.VaultOps.handleWithdrawCollateral ACC_MEM_LO (serializeTx cN ms [ownerKey] ix w.progId) = .ok () t ∧
    (∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
      (matcherIxGuard : ByteArray → Prop), allowedSigners ownerKey ∧ ¬ isOffCurve ownerKey →
      ProgramAgaveStep w.progId Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
        matcherIxGuard cN (commitTx cN ms [ownerKey] t) [ownerKey]) ∧
    (∀ key, key ≠ w.dexKey → key ≠ pflKey → key ≠ destKey → key ≠ w.vaultKey →
      (commitTx cN ms [ownerKey] t).accts key = cN.accts key) ∧
    (let post := commitTx cN ms [ownerKey] t
    ∃ d' f' vlt' dst', post.accts w.dexKey = some d' ∧ post.accts pflKey = some f' ∧
      post.accts w.vaultKey = some vlt' ∧ post.accts destKey = some dst' ∧ d'.owner = w.progId ∧
      f'.owner = w.progId ∧ vlt'.owner = vlt.owner ∧ dst'.owner = dst.owner ∧ d'.data.size = d.data.size ∧
      f'.data.size = f.data.size ∧ vlt'.data.size = vlt.data.size ∧ dst'.data.size = dst.data.size ∧
      (dexOf d').totalCapital = (dexOf d).totalCapital - amount ∧
      (dexOf d').vaultBalance = (dexOf d).vaultBalance - amount ∧
      (pflOf f').capital = (pflOf f).capital - amount ∧ vlt'.splAmount = vlt.splAmount - amount ∧
      dst'.splAmount = dst.splAmount + amount ∧ (∀ j : UInt64, j.toNat < 8 →
        portfolioLayout.readSlotBytes f'.data j.toNat = portfolioLayout.readSlotBytes f.data j.toNat)) := by
  obtain ⟨tC, vB, sB, hD, hV, hS, hM, hO, hDel⟩ :=
    portfolio_backing_from_genesis w genesis step scope hd hf hvlt ⟨pflLive, linked.1⟩ capGe
  exact op7_withdraw_open_multiLeg_live_constructive cN w.progId w.dexKey pflKey ownerKey destKey mintKey w.vaultKey
    tokKey trailKeys d f dst mnt vlt mktAcct ix amount bounds distinct hd hf hdst hmnt hvlt hmkt ixOp ixLen ixAmt
    amtPos ⟨hD.1, pflLive.1⟩ mktOwn mktSz mktMagic hk1 hk8 ⟨hD.2.1, pflLive.2.1⟩ ⟨hD.2.2, pflLive.2.2⟩ linked tokId
    dexMint hV openLegs capGe noOv imOk tC vB ⟨hS.1, splOwn.1, splOwn.2⟩ ⟨hS.2.1, splSz.1, splSz.2⟩ mintInit mintDec
    hS.2.2 destSt (hM.trans dexMint) destMint vaultNN destNN hO sB splNoOv pda offCurve
    (fun h1 => absurd (hDel.symm.trans h1) (by decide))

/-- Genesis-backed `handleWithdraw_end_to_end` for insurance/buffer pools. -/
theorem handleWithdraw_end_to_end_from_genesis {mktKey : Pubkey} {kind : UInt8} {s : SvmState}
    {input : Ptr} {n : UInt64} {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64} {d m vlt : ChainAcct}
    (sDex : AcctViewSync cN s dex w.dexKey d) (sMkt : AcctViewSync cN s mkt mktKey m)
    (sVlt : AcctViewSync cN s vault w.vaultKey vlt) (hMkt : IsMktAcct w.progId m ∧ (mktOf m).dex = w.dexKey)
    (g : WdGuards s pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix)
    (mktCash : s.readU64 (mkt.dataPtr + poolCashOff kind) = ins)
    (H : (∀ payout : UInt64, payout.toNat = wdPayNat s ix pool.dataPtr receipt.dataPtr ins →
        CorePoolBacking kind s dex mkt vault payout) →
      EndToEndPoolHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (kindByte : s.readU8 (pool.dataPtr + InsPoolOff.poolKind) = kind) :
    ∃ sPost, InsWdPost kind input pool receipt mkt destTok vault ix ins s sPost :=
  handleWithdraw_end_to_end
    (H fun _ hPay => corePoolBacking_from_genesis w genesis step scope sDex sMkt sVlt hMkt g mktCash hPay) kindByte

/-- Genesis-backed cross-tx request -> wait -> withdraw composition for insurance/buffer pools. -/
theorem ins_delayed_request_and_withdraw_from_genesis {mktKey : Pubkey} {kind : UInt8} {s0 s1' : SvmState}
    {inputR inputW : Ptr} {n : UInt64}
    {poolR recR ownerR mktR poolW recW ownerW dexW mktW destW mintW vaultW tokW percW : AccountView}
    {ixR ixW : LeanSVM.ByteSlice} {progIdR progIdW : Ptr} {ins : UInt64} {d m vlt : ChainAcct}
    (hpeekR : peekPoolKind inputR s0 = .ok kind s0)
    (Hreq : ReqHyps s0 kind inputR poolR recR ownerR mktR ixR progIdR) (mRecW : inAccMem recW.dataPtr 136)
    (layDelay : inAccMem (poolR.dataPtr + InsPoolOff.withdrawDelaySlots) 8)
    (disjDelay : (poolR.dataPtr + InsPoolOff.withdrawDelaySlots).toNat + 8 ≤ recR.dataPtr.toNat ∨
      recR.dataPtr.toNat + 136 ≤ (poolR.dataPtr + InsPoolOff.withdrawDelaySlots).toNat)
    (hMatured : s0.slot + s0.readU64 (poolR.dataPtr + InsPoolOff.withdrawDelaySlots) ≤ s1'.slot)
    (hBurnLeReq : s1'.readU64 (ixW.ptr + 1) ≤ s0.readU64 (ixR.ptr + 1))
    (hSync : ∀ s1, handleRequestWithdrawK kind inputR s0 = .ok () s1 →
      ReqPost s0 s1 kind poolR recR mktR ixR → InsCrossTxSync poolR recR poolW recW s1 s1')
    (sDex : AcctViewSync cN s1' dexW w.dexKey d) (sMkt : AcctViewSync cN s1' mktW mktKey m)
    (sVlt : AcctViewSync cN s1' vaultW w.vaultKey vlt) (hMkt : IsMktAcct w.progId m ∧ (mktOf m).dex = w.dexKey)
    (g : WdGuards s1' poolW recW ownerW dexW mktW destW mintW vaultW tokW percW progIdW ixW)
    (mktCash : s1'.readU64 (mktW.dataPtr + poolCashOff kind) = ins)
    (Hw : InsDelayedReady s1' poolW recW ixW →
      (∀ payout : UInt64, payout.toNat = wdPayNat s1' ixW poolW.dataPtr recW.dataPtr ins →
        CorePoolBacking kind s1' dexW mktW vaultW payout) →
      EndToEndPoolHyps kind s1' inputW n poolW recW ownerW dexW mktW destW mintW vaultW tokW percW progIdW ixW ins)
    (kindByte : s1'.readU8 (poolW.dataPtr + InsPoolOff.poolKind) = kind) :
    ∃ s1 sPost, handleRequestWithdraw inputR s0 = .ok () s1 ∧ handleRequestWithdrawK kind inputR s0 = .ok () s1 ∧
      ReqPost s0 s1 kind poolR recR mktR ixR ∧ InsCrossTxSync poolR recR poolW recW s1 s1' ∧
      wdPayNat s1' ixW poolW.dataPtr recW.dataPtr ins =
        min (floorMulDiv (s1'.readU64 (ixW.ptr + 1)).toNat ins.toNat
              (s1'.readU64 (poolW.dataPtr + InsPoolOff.totalShares)).toNat)
            (floorMulDiv (s1'.readU64 (ixW.ptr + 1)).toNat (reqCap s0 kind poolR mktR ixR).toNat
              (s0.readU64 (ixR.ptr + 1)).toNat) ∧
      InsWdPost kind inputW poolW recW mktW destW vaultW ixW ins s1' sPost := by
  obtain ⟨s1, sPost, hReqK, hPostR, sync, hWd, hTot, hSh, hPay, hPayout⟩ :=
    ins_delayed_request_and_withdraw_end_to_end Hreq mRecW layDelay disjDelay hMatured hBurnLeReq hSync
      (fun hDel => Hw hDel fun _ hPay =>
        corePoolBacking_from_genesis w genesis step scope sDex sMkt sVlt hMkt g mktCash hPay) kindByte
  exact ⟨s1, sPost, by simp only [handleRequestWithdraw, Bind.bind, SolanaM.bind, hpeekR, hReqK],
    hReqK, hPostR, sync, hPay, hWd, hTot, hSh, hPayout⟩

/-- Genesis-backed `vault_withdraw_delayed_dispatch_general` for vault LP delayed open-portfolio exits. -/
theorem vault_withdraw_delayed_dispatch_general_from_genesis {pflKey : Pubkey} {nAccounts : UInt64}
    (input : Ptr) (a : Accs) (mkts : List AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    {d f vlt : ChainAcct} (sDex : AcctViewSync cN s a.dex w.dexKey d)
    (sPfl : AcctViewSync cN s a.vaultPfl pflKey f) (sVlt : AcctViewSync cN s a.dexVault w.vaultKey vlt)
    (hPfl : IsPflAcct w.progId f ∧ (pflOf f).dex = w.dexKey)
    (capGe : 0 < (payoutOfFull a ix s).toNat →
      (payoutOfFull a ix s).toNat ≤ (s.readU64 (a.vaultPfl.dataPtr + PflOff.capital)).toNat)
    (hOpen : 1 ≤ mkts.length ∧ mkts.length ≤ 8) (hDelay : s.readU64 (a.vault.dataPtr + PvOff.withdrawDelaySlots) > 0)
    (hPendPos : s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) > 0)
    (hBurnLe : s.readU64 (ix.ptr + 1) ≤ s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares))
    (hMatured : s.readU64 (a.receipt.dataPtr + PvRecOff.withdrawUnlockSlot) ≤ s.slot)
    (safe : WithdrawSafety a mkts nAccounts s) (hdr : HdrN nAccounts input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0) (layT : LayTrail a ix mkts)
    (nh : NavHyp a ix s.slot s) (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (BH : BalHyps a) (PH : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (general : 0 < (payoutOfFull a ix s).toNat → VaultOp7Backing s a (payoutOfFull a ix s) →
      GeneralOp7TrailHyps s a mkts (payoutOfFull a ix s)) (fallback : VerifyCpiHandler)
    (handler : s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s a.percProg) (coreDispatchAtSlot s.slot) fallback)
    (budget : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC) (opcode : s.readU8 ix.ptr = 3) :
    ∃ v, PercolatorVault.dispatch input s = .ok () v ∧
      WithdrawPostFull a ix s v (fun x => Wall a x ∨ AbstractVaultWithdrawCpi.CpiFoot s (WViews a mkts) x) ∧
      payoutOfFull a ix s = (let live := payoutOf a ix s
        let capLim := UInt64.ofNat (floorMulDiv (s.readU64 (ix.ptr + 1)).toNat
          (s.readU64 (a.receipt.dataPtr + PvRecOff.exitCapPayout)).toNat
          (s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)).toNat)
        if live ≤ capLim then live else capLim) ∧
      (s.readU64 (ix.ptr + 1) = s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) →
        payoutOfFull a ix s = (let live := payoutOf a ix s
          let exitCap := s.readU64 (a.receipt.dataPtr + PvRecOff.exitCapPayout)
          if live ≤ exitCap then live else exitCap) ∧
        v.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) = 0 ∧
        v.readU64 (a.receipt.dataPtr + PvRecOff.withdrawRequestSlot) = 0 ∧
        v.readU64 (a.receipt.dataPtr + PvRecOff.withdrawUnlockSlot) = 0 ∧
        v.readU64 (a.receipt.dataPtr + PvRecOff.exitCapPayout) = 0) :=
  vault_withdraw_delayed_dispatch_general input a mkts ix progId s hOpen hDelay hPendPos hBurnLe hMatured
    safe hdr room align layT nh fh h BH PH
    (fun hp => general hp (vaultOp7Backing_from_genesis w genesis step scope sDex sPfl sVlt hPfl (capGe hp)))
    fallback handler budget opcode
end GenesisExits

end Percolator.Verify.AbstractGenesisNonFlatExits

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGenesisNonFlatExits."
