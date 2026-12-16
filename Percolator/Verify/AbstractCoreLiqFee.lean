/-
  Percolator.Verify.AbstractCoreLiqFee
  SPL-fee stage extraction and `AbsRel` update bridge for compiled `handleLiquidate` (Op 12).
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCoreHelpers
import Percolator.Verify.AbstractCoreTradeBridge
import Percolator.Verify.AbstractTradeWire2
import LeanSVM.Verify.Hygiene
namespace Percolator.Verify.AbstractCoreLiqFee
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.AgaveAuto Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractTradeWire1
open Percolator.Verify.AbstractTradeWire2 Percolator.Verify.TypedLiqPhases
open Percolator.Verify.AbstractLiqMode1Base Percolator.Verify.TypedLiqId Percolator.Verify.TypedLiqEnv4
open Percolator.Verify.AbstractVaultSpecs (VaultTokenFields token_slot_present)
open LeanSVM.Verify.SplTokenSpecs
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCoreTradeBridge
/-! ## 1. `AbsRel` Bridge for SPL-Fee Liquidation -/
theorem absRel_liq_spl_step {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld}
    {kDex kMkt kVic kVault kLiqTok : Pubkey} {kLiqPfl : Option Pubkey}
    {aD aM aV aVault aLiq aD' aM' aV' aVault' aLiq' : ChainAcct}
    {d' : Dex} {m' : Market} {pV' : PortfolioState} {vBal' lBal' : Nat}
    {pfls' : Pubkey → Option PortfolioState}
    (hR : AbsRel progId c w) (hSlot : c'.slot = c.slot)
    (hD : c.accts kDex = some aD) (hDSz : aD.data.size = 136) (hM : c.accts kMkt = some aM) (hMSz : aM.data.size = 464)
    (hV : c.accts kVic = some aV) (hVSz : aV.data.size = 976) (hVa : c.accts kVault = some aVault)
    (hVaSz : aVault.data.size = 165) (hLq : c.accts kLiqTok = some aLiq) (hLqSz : aLiq.data.size = 165)
    (hD' : c'.accts kDex = some aD') (hIsD' : IsDexAcct progId aD') (hRdD' : dexOf aD' = d')
    (hM' : c'.accts kMkt = some aM') (hIsM' : IsMktAcct progId aM') (hRdM' : mktOf aM' = m')
    (hV' : c'.accts kVic = some aV') (hIsV' : IsPflAcct progId aV')
    (hHdrV' : pflOf aV' = pV'.hdr) (hLegsV' : ∀ j : Fin 8, legOf aV' j.val = pV'.legs j)
    (hVa' : c'.accts kVault = some aVault') (hIsVa' : aVault'.isInitSplTokenV1)
    (hAmtVa' : aVault'.splAmount.toNat = vBal') (hLq' : c'.accts kLiqTok = some aLiq')
    (hIsLq' : aLiq'.isInitSplTokenV1) (hAmtLq' : aLiq'.splAmount.toNat = lBal')
    (hPfl2 : match kLiqPfl with
      | none => pfls' = mapUpdate w.portfolios kVic pV'
      | some kQ => ∃ aQ aQ' pQ', c.accts kQ = some aQ ∧ aQ.data.size = 976 ∧ c'.accts kQ = some aQ' ∧
          IsPflAcct progId aQ' ∧ pflOf aQ' = pQ'.hdr ∧ (∀ j : Fin 8, legOf aQ' j.val = pQ'.legs j) ∧
          pfls' = mapUpdate (mapUpdate w.portfolios kVic pV') kQ pQ')
    (hOth : ∀ k, k ≠ kDex → k ≠ kMkt → k ≠ kVic → k ≠ kVault → k ≠ kLiqTok →
      kLiqPfl ≠ some k → AcctUntouched c c' k) :
    AbsRel progId c' { w with
      dex := mapUpdate w.dex kDex d', markets := mapUpdate w.markets kMkt m', portfolios := pfls'
      splBalances := mapUpdate (mapUpdate w.splBalances kVault vBal') kLiqTok lBal' } := by
  have szD : AcctHasSize c c' kDex 136 := ⟨aD, aD', hD, hD', hDSz, dex_size_val ▸ hIsD'.2.1⟩
  have szM : AcctHasSize c c' kMkt 464 := ⟨aM, aM', hM, hM', hMSz, mkt_size_val ▸ hIsM'.2.1⟩
  have szV : AcctHasSize c c' kVic 976 := ⟨aV, aV', hV, hV', hVSz, pfl_size_val ▸ hIsV'.2.1⟩
  have szVa : AcctHasSize c c' kVault 165 := ⟨aVault, aVault', hVa, hVa', hVaSz, hIsVa'.2.1⟩
  have szLq : AcctHasSize c c' kLiqTok 165 := ⟨aLiq, aLiq', hLq, hLq', hLqSz, hIsLq'.2.1⟩
  have hNP (k : Pubkey) (h0 : k ≠ kDex) (h1 : k ≠ kMkt) (h2 : k ≠ kVic)
      (h3 : k ≠ kVault) (h4 : k ≠ kLiqTok) : AcctUntouched c c' k ∨ AcctHasSize c c' k 976 := by
    by_cases hQ : kLiqPfl = some k
    · subst hQ
      obtain ⟨aQ, aQ', _, hQ, hQSz, hQ', hIsQ', _⟩ := hPfl2
      exact Or.inr ⟨aQ, aQ', hQ, hQ', hQSz, pfl_size_val ▸ hIsQ'.2.1⟩
    · exact Or.inl (hOth k h0 h1 h2 h3 h4 hQ)
  refine ⟨by rw [hSlot, hR.slotEq], fun k d => ?_, fun k m => ?_, fun k p => ?_, fun k bal => ?_⟩
  · exact dex_upd hR hD' hIsD' hRdD' (fun h0 =>
      if h1 : k = kMkt then Or.inr ⟨464, by decide, h1 ▸ szM⟩
      else if h2 : k = kVic then Or.inr ⟨976, by decide, h2 ▸ szV⟩
      else if h3 : k = kVault then Or.inr ⟨165, by decide, h3 ▸ szVa⟩
      else if h4 : k = kLiqTok then Or.inr ⟨165, by decide, h4 ▸ szLq⟩
      else (hNP k h0 h1 h2 h3 h4).imp id fun h => ⟨976, by decide, h⟩) d
  · exact mkt_upd hR hM' hIsM' hRdM' (fun h1 =>
      if h0 : k = kDex then Or.inr ⟨136, by decide, h0 ▸ szD⟩
      else if h2 : k = kVic then Or.inr ⟨976, by decide, h2 ▸ szV⟩
      else if h3 : k = kVault then Or.inr ⟨165, by decide, h3 ▸ szVa⟩
      else if h4 : k = kLiqTok then Or.inr ⟨165, by decide, h4 ▸ szLq⟩
      else (hNP k h0 h1 h2 h3 h4).imp id fun h => ⟨976, by decide, h⟩) m
  · dsimp only
    cases kLiqPfl with
    | none =>
      rw [hPfl2]
      exact pfl1_upd hR hV' hIsV' hHdrV' hLegsV' (fun h2 =>
        if h0 : k = kDex then Or.inr ⟨136, by decide, h0 ▸ szD⟩
        else if h1 : k = kMkt then Or.inr ⟨464, by decide, h1 ▸ szM⟩
        else if h3 : k = kVault then Or.inr ⟨165, by decide, h3 ▸ szVa⟩
        else if h4 : k = kLiqTok then Or.inr ⟨165, by decide, h4 ▸ szLq⟩
        else Or.inl (hOth k h0 h1 h2 h3 h4 nofun)) p
    | some kQ =>
      obtain ⟨_, aQ', pQ', _, _, hQ', hIsQ', hHQ', hLQ', hEqP⟩ := hPfl2
      rw [hEqP]
      exact pfl2_upd hR hV' hIsV' hHdrV' hLegsV' hQ' hIsQ' hHQ' hLQ' (fun h2 hQ =>
        if h0 : k = kDex then Or.inr ⟨136, by decide, h0 ▸ szD⟩
        else if h1 : k = kMkt then Or.inr ⟨464, by decide, h1 ▸ szM⟩
        else if h3 : k = kVault then Or.inr ⟨165, by decide, h3 ▸ szVa⟩
        else if h4 : k = kLiqTok then Or.inr ⟨165, by decide, h4 ▸ szLq⟩
        else Or.inl (hOth k h0 h1 h2 h3 h4 fun eq => hQ (Option.some.inj eq).symm)) p
  · exact spl2_upd hR hVa' hIsVa' hAmtVa' hLq' hIsLq' hAmtLq' (fun h3 h4 =>
      if h0 : k = kDex then Or.inr ⟨136, by decide, h0 ▸ szD⟩
      else if h1 : k = kMkt then Or.inr ⟨464, by decide, h1 ▸ szM⟩
      else if h2 : k = kVic then Or.inr ⟨976, by decide, h2 ▸ szV⟩
      else (hNP k h0 h1 h2 h3 h4).imp id fun h => ⟨976, by decide, h⟩) bal

/-! ## 2. SPL Token Commit Readback & Fee Stage -/
private theorem spl_slot_readback {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {b : TxSlotBundle c metas signers ix progId 7} {i : Fin 7}
    {sD t post : SvmState} (nd : b.nonDup i = true)
    (pre : MemStackOr b.sPre sD (TxCommitFrame.dirtyData b ([0, 1, 2] : List (Fin 7))))
    (header : AccMemUnchanged post t (b.slotPtr i.val) 253) (clean : i ∉ ([0, 1, 2] : List (Fin 7)))
    (hz : (b.acct i).data.size = 165) (hw : metaIsWritable metas (b.key i) = true)
    (ownD : accOwner sD (b.slotPtr i.val) = splTokenProgId)
    (length : t.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165)
    (owner : accOwner t (b.slotPtr i.val) = splTokenProgId) (state : splState t (b.slotPtr i.val) = 1) :
    VaultTokenFields.read sD (b.dataPtr i.val) = VaultTokenFields.readBytes (b.acct i).data ∧
      ∃ a', (commitTx c metas signers post).accts (b.key i) = some a' ∧ a'.isInitSplTokenV1 ∧
        a'.splMint = splMint t (b.slotPtr i.val) ∧ a'.splOwner = splOwner t (b.slotPtr i.val) ∧
        a'.splDelegateOpt = t.readU32 (b.dataPtr i.val + 72) ∧ a'.splAmount = splBalance t (b.slotPtr i.val) := by
  have old := (b.slot_hdr_info_of_unchanged nd (b.hdr_unchanged_of_inDirtyDataSlots pre nd)).2.1.symm.trans ownD
  have fit : VaultTokenFields.size.toNat ≤ (b.acct i).data.size := hz ▸ by decide
  have inside := FrameAuto.slot_data_span nd (Nat.le_add_right_of_le fit)
  have rI := (VaultTokenFields.read_eq_of_mem_agree (FrameAuto.slot_spanValid inside nd)
    (cleanSlot_unchanged pre inside nd clean)).trans
      (VaultTokenFields.readBytes_eq_read_pre b nd fit).symm
  have valid := FrameAuto.slot_spanValid
    (FrameAuto.slot_base_span (b := b) (i := i) (w := 253) (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))) nd
  have len := (header.readU64 (off := ABI.accDataLenOffset) valid (by decide)).trans length
  have own := (header.readPubkey (off := ABI.accOwnerOffset) valid (by decide)).trans owner
  have rd := TxCommitFrame.readback_of_fields ⟨nd, hw⟩ (own.trans old.symm)
    ((congrArg UInt64.toNat len).trans hz.symm)
  have fields := (rd.readStruct (svm_codec VaultTokenFields) fit).trans
    (VaultTokenFields.read_eq_of_mem_agree (FrameAuto.slot_spanValid inside nd)
      (header.subspan (off := ABI.accDataOffset) valid (by decide)).symm)
  exact ⟨rI, _, rd.lookup, ⟨rd.owner_eq.trans old, rd.data_size_eq.trans hz,
    (congrArg VaultTokenFields.state fields).trans state⟩, congrArg VaultTokenFields.mint fields,
    congrArg VaultTokenFields.wallet fields, congrArg VaultTokenFields.delegateOpt fields,
    congrArg VaultTokenFields.amount fields⟩

/-- Post-fee-stage summary for Op 12 (`handleLiquidate`), independent of `TypedWorld`. -/
structure LiqFeeInfo {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId 7)
    (hCpi : VerifyCpiHandler) (w : AbstractWorld) (sFeeIn sFee : SvmState) (liqFee : UInt64)
    (dsS : List Nat) (spl' : Pubkey → Option Nat) : Prop where
  mktEq : Market.read sFee (b.dataPtr 1) = Market.read sFeeIn (b.dataPtr 1)
  hdsS : ∀ j ∈ dsS, j = 3 ∨ j = 5
  foot : MemStackOr (b.sPreCpi hCpi) sFee (fun x =>
    (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots dsS x) ∨ x.toNat < ACC_MEM_LO.toNat)
  id : DMId (b.sPreCpi hCpi) sFee (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
  keeps : MktGlobalInv (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)) →
    DexBucketsConserved (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)) →
    MktGlobalInv (Market.read sFee (b.dataPtr 1)) ∧ DexBucketsConserved (Dex.read sFee (b.dataPtr 0)) ∧
    mktFrozenFields (Market.read sFee (b.dataPtr 1)) = mktFrozenFields (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)) ∧
    (Dex.read sFee (b.dataPtr 0)).quoteMint = (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)).quoteMint ∧
    (Dex.read sFee (b.dataPtr 0)).vaultPda = (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)).vaultPda ∧
    (Dex.read sFee (b.dataPtr 0)).vaultBalance.toNat + liqFee.toNat =
      (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)).vaultBalance.toNat
  room : StackRoom sFee 456
  credit : (PortfolioHeader.read sFee (b.dataPtr 2)).capital.toNat +
      (PortfolioHeader.read sFee (b.dataPtr 2)).totalLockedMm.toNat +
      (Dex.read sFeeIn (b.dataPtr 0)).totalCapital.toNat =
    (PortfolioHeader.read sFeeIn (b.dataPtr 2)).capital.toNat +
      (PortfolioHeader.read sFeeIn (b.dataPtr 2)).totalLockedMm.toNat +
      (Dex.read sFee (b.dataPtr 0)).totalCapital.toNat
  splEff : (liqFee = 0 ∧ dsS = [] ∧ spl' = w.splBalances) ∨
    (0 < liqFee.toNat ∧ dsS = [5, 3] ∧ b.key 3 ≠ b.key 5 ∧
      ∃ vBal lBal, w.splBalances (b.key 5) = some vBal ∧
        (∀ s, w.splBalances (b.key 3) = some s → s = lBal) ∧
        liqFee.toNat ≤ vBal ∧ lBal + liqFee.toNat < 2 ^ 64 ∧
        spl' = mapUpdate (mapUpdate w.splBalances (b.key 5) (vBal - liqFee.toNat))
          (b.key 3) (lBal + liqFee.toNat) ∧
        ∀ {sPost : SvmState} {ds : List Nat}, MemStackOr sFee sPost (DirtyData b ds) →
          (∀ j ∈ ds, j < 3 ∨ j = 7) →
          c.accts (b.key 5) = some (b.acct 5) ∧ (b.acct 5).data.size = 165 ∧
          c.accts (b.key 3) = some (b.acct 3) ∧ (b.acct 3).data.size = 165 ∧
          (∃ a5', (commitTx c metas signers sPost).accts (b.key 5) = some a5' ∧
            a5'.isInitSplTokenV1 ∧ a5'.splAmount.toNat = vBal - liqFee.toNat) ∧
          (∃ a3', (commitTx c metas signers sPost).accts (b.key 3) = some a3' ∧
            a3'.isInitSplTokenV1 ∧ a3'.splMint = (b.acct 3).splMint ∧
            a3'.splOwner = (b.acct 3).splOwner ∧ a3'.splDelegateOpt = (b.acct 3).splDelegateOpt ∧
            a3'.splAmount.toNat = lBal + liqFee.toNat))

theorem liq_fee_agree6 {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {b : TxSlotBundle c metas signers ix progId 7}
    {hCpi : VerifyCpiHandler} {w : AbstractWorld} {sFeeIn sFee : SvmState} {liqFee : UInt64}
    {dsS : List Nat} {spl' : Pubkey → Option Nat}
    (FI : LiqFeeInfo b hCpi w sFeeIn sFee liqFee dsS spl') (hnd : ∀ i, b.nonDup i = true)
    (x : Ptr) (hx : (b.slotPtr 6).toNat ≤ x.toNat) : sFee.mem x = (b.sPreCpi hCpi).mem x := by
  have above := Nat.le_trans (b.slot_info (hnd 6)).1 hx
  have below {ds' : List Nat} (earlier : ∀ j ∈ ds', j < 6) (hit : b.inDirtySlots ds' x) :
      x.toNat < (b.slotPtr 6).toNat := by
    obtain ⟨j, mem, ndj, _, stop⟩ := hit
    have mono := slotPtr_mono b (Nat.le_of_lt (earlier j mem)) (Nat.le_trans (by decide : 6 ≤ 7) b.hLen)
    have sep := TxCommitFrame.slotDisjoint (Fin.ne_of_lt (earlier j mem)) ndj (hnd 6)
    change _ ≤ (b.slotPtr 6).toNat ∨ (b.slotPtr 6).toNat + _ + _ + _ ≤ _ at sep
    omega
  have hMem012 {j : Nat} (h : j ∈ ([0, 1, 2] : List Nat)) : j < 6 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  exact FI.foot x (not_or.mpr ⟨Nat.not_lt_of_ge (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
    above), not_or.mpr ⟨fun hit => Nat.not_lt_of_ge hx (hit.elim
      (fun ⟨j, _, mj, _, hit⟩ => below (fun _ hj => hMem012 hj)
        (b.inDirtyDataSlots_sub_inDirtySlots ⟨⟨j, Nat.lt_trans (hMem012 mj) (by decide)⟩, mj, hnd _, hit⟩))
      (below fun j hj => (FI.hdsS j hj).elim (fun h => h ▸ by decide) (fun h => h ▸ by decide))),
      Nat.not_lt_of_ge above⟩⟩)

theorem liq_fee_extract {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {b : TxSlotBundle c metas signers ix progId 7} {hCpi : VerifyCpiHandler}
    {sFeeIn sFee : SvmState} {cap lock liqFee slotIdx : UInt64} {vBal : Nat}
    (hR : AbsRel progId c w) (accounts : DMPCtx c metas signers ix progId)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)) (hnd : ∀ i, b.nonDup i = true)
    (hPol : CpiPolicyAgave progId hCpi) (hi : slotIdx.toNat < 8) (room : StackRoom sFeeIn (448 + 456))
    (cert : TxCert (b.sPreCpi hCpi) sFeeIn (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hCap : (PortfolioHeader.read sFeeIn (b.dataPtr 2)).capital = cap)
    (hLock : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm = lock)
    (hMP : TypedLiqMeta.MPq (b.sPreCpi hCpi) sFeeIn) (hLe : liqFee.toNat ≤ cap.toNat + lock.toNat)
    (hTok1 : b.key 6 = splTokenProgId) (hvBal : w.splBalances (b.key 5) = some vBal)
    (hvAmt : (b.acct 5).splAmount.toNat = vBal)
    (hFeeBlk : liqFeeBlock (b.dataPtr 0) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) slotIdx) cap lock liqFee
      (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (AccountView.keyPtr (b.slotPtr 0)) sFeeIn = .ok () sFee) :
    ∃ dsS spl', LiqFeeInfo b hCpi w sFeeIn sFee liqFee dsS spl' := by
  obtain ⟨hF, hI, hK, _⟩ := cert
  have prefixFrame : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]) :=
    hF.weaken fun _ => pflFoot_inDirty b hnd accounts
  rcases liqFeeBlock_readback pf hi _ _ liqFee _ _ _ _ _ hCap hLock hLe hFeeBlk with
    ⟨hZ, rfl⟩ | ⟨hPos, sD, H, L, ctxD, magic, dexKey, _, hc, hl, _, C, V, runtime, hspD, hCPI⟩
  · refine ⟨[], w.splBalances, rfl, nofun, prefixFrame.weaken (fun _ => Or.inl ∘ Or.inl ∘ dirty_lift), hI,
      fun mk dx => ⟨(hK mk dx).1, (hK mk dx).2.2.2.2.2, (hK mk dx).2.1, (hK mk dx).2.2.1,
        (hK mk dx).2.2.2.1, by simp [hZ, (hK mk dx).2.2.2.2.1]⟩,
      room.mono (by omega), rfl, Or.inl ⟨hZ, rfl, rfl⟩⟩
  · have frame := prefixFrame.trans_same ((ctxD.w.weaken fun _ h => AbstractKernelInvPfl.wall_pflFoot pf hi h).weaken
      fun _ => pflFoot_inDirty b hnd accounts)
    have frameD : MemStackOr b.sPre sD (TxCommitFrame.dirtyData b ([0, 1, 2] : List (Fin 7))) := frame
    have seed := FrameAuto.slot_subspan (b := b) (i := 0) (off := ABI.accKeyOffset) (w := 32) (hnd 0)
      (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))
    have hb := (room.of_sp_eq hspD).mono (by decide : 449 ≤ 448 + 456)
    have hCallerD : sD.callerProgramId = pubkeyToBytes progId :=
      runtime.2.trans (hMP.2.trans (serializeTx_resets_runtime c metas signers ix progId).2.2.2.2)
    have policy : CpiPolicyAgave (bytesToPubkey sD.callerProgramId) sD.cpiHandler := by
      rwa [hCallerD, bytesToPubkey_pubkeyToBytes, runtime.1.trans hMP.1]
    have hPrivD : sD.callerSlotPrivileges = b.sPre.callerSlotPrivileges := runtime.3.trans hMP.3
    let slots : TxCommitFrame.TransferSlots b := ⟨6, 5, 4, 3, 5, hnd 6, hnd 5, hnd 4, hnd 3, hnd 5, by decide, hTok1⟩
    have ctx := TransferContext.of_bundle slots frameD
    obtain ⟨tpost, cpiFrame, _, hstk, _⟩ := SplTransferAuto.spl_transfer_checked_signed_postgen_spec policy hb
      (SplTransferAuto.TransferGeometry.of_context ctx).1 (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1)
      (FrameAuto.slot_spanValid seed (hnd 0)).2 (fun _ => ctx.disjoint) hCPI
    obtain ⟨hSW, hDW, ownsSrc, ownsDst, lenSrc, lenDst, -, -, -, md⟩ := tpost.pre
    have z5 := (readAccDataLen_of_dataFrame frameD (hnd 5)).symm.trans (congrArg UInt64.toNat lenSrc)
    have z3 := (readAccDataLen_of_dataFrame frameD (hnd 3)).symm.trans (congrArg UInt64.toNat lenDst)
    have wr {i : Fin 7} (hiw : accCallerWritable sD (b.slotPtr i.val) = true) : metaIsWritable metas (b.key i) = true :=
      (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c metas signers ix progId b.hB hPrivD
        (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i))).mp hiw
    have cpiMem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
      fun x hx => TxCommitFrame.transfer_slotFrame (hnd 5) (hnd 3) tpost.frame x
        (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))
    have clr {i : Fin 7} (cl : i.val ∉ ([5, 3] : List Nat)) {sz : UInt64} (fit : sz.toNat ≤ (b.acct i).data.size)
        (x : Ptr) (hx : inSpan (b.dataPtr i.val) sz x) : ¬ (b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
      have r := FrameAuto.slot_data_span (hnd i) (Nat.le_add_right_of_le fit)
      fun h => slot_avoid b (ds0 := []) (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i)) cl
        ⟨Nat.le_trans r.1 hx.1, Nat.lt_of_lt_of_le hx.2 r.2⟩ (Or.inl nofun) (Or.imp_left Or.inr h)
    have eD := Dex.read_eq_of_memStackOr pf.vd cpiMem (clr (i := 0) (by decide) (size_le accounts.hD accounts.szD))
    have eM := Market.read_eq_of_memStackOr pf.vm cpiMem (clr (i := 1) (by decide) (size_le accounts.hM accounts.szM))
    obtain ⟨eH, -⟩ := pfl_read_frame pf cpiMem (clr (i := 2) (by decide) (size_le accounts.hP accounts.szP))
    obtain ⟨-, funded, noOv, debit, credit⟩ := tpost.effect.2.resolve_left (fun h => ctx.distinct h.1)
    have rdPre {i : Fin 7} (cl : i ∉ ([0, 1, 2] : List (Fin 7))) (hz : (b.acct i).data.size = 165) :
        splBalance sD (b.slotPtr i.val) = (b.acct i).splAmount :=
      congrArg VaultTokenFields.amount <| (VaultTokenFields.read_eq_of_mem_agree
        (FrameAuto.slot_spanValid (FrameAuto.slot_data_span (hnd i) (Nat.le_add_right_of_le (hz ▸ by decide))) (hnd i))
        (cleanSlot_unchanged frameD (FrameAuto.slot_data_span (hnd i)
          (Nat.le_add_right_of_le (hz ▸ by decide))) (hnd i) cl)).trans
        (VaultTokenFields.readBytes_eq_read_pre b (hnd i) (hz ▸ by decide)).symm
    rw [rdPre (i := 5) (by decide) z5] at funded debit
    rw [rdPre (i := 3) (by decide) z3] at noOv credit
    refine ⟨[5, 3], mapUpdate (mapUpdate w.splBalances (b.key 5) (vBal - liqFee.toNat))
        (b.key 3) ((b.acct 3).splAmount.toNat + liqFee.toNat), eM.trans ctxD.rm,
      fun j h => (by simpa using h : j = 5 ∨ j = 3).symm,
      (frame.trans cpiMem).weaken fun _ h => h.elim (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr),
      hI.trans (DMId.trans ⟨ctxD.rd ▸ rfl, ctxD.rm ▸ rfl, ctxD.rm ▸ rfl, ctxD.rh ▸ magic, ctxD.rh ▸ dexKey⟩
        (dmid_of_reads eD eM eH)),
      fun mk dx => by
        have keep := hK mk dx
        have eDf := eD.trans ctxD.rd
        have bck : (feeDex (Dex.read sFeeIn (b.dataPtr 0)) liqFee).vaultBalance.toNat + liqFee.toNat =
            (Dex.read sFeeIn (b.dataPtr 0)).vaultBalance.toNat ∧
            (DexBucketsConserved (Dex.read sFeeIn (b.dataPtr 0)) →
              DexBucketsConserved (feeDex (Dex.read sFeeIn (b.dataPtr 0)) liqFee)) := by
          simp only [feeDex, DexBucketsConserved]
          svm_u64_arith
        exact ⟨(eM.trans ctxD.rm) ▸ keep.1, eDf ▸ bck.2 keep.2.2.2.2.2, (eM.trans ctxD.rm) ▸ keep.2.1,
          eDf ▸ keep.2.2.1, eDf ▸ keep.2.2.2.1,
          (congrArg (·.vaultBalance.toNat + liqFee.toNat) eDf).trans
            (bck.1.trans (congrArg UInt64.toNat keep.2.2.2.2.1))⟩,
      StackStep.room_after (need := 456) (k := 448) ((room.of_sp_eq hspD).mono (by omega))
        ⟨Nat.le_of_eq ((congrArg UInt64.toNat hstk).trans
          (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1))).symm, cpiFrame.spLe⟩,
      by
        rw [eD, eH, ctxD.rd, ctxD.rh, hCap]
        have hff : (feeFreeOf liqFee cap).toNat ≤ liqFee.toNat := by
          change (minU liqFee cap).toNat ≤ liqFee.toNat
          rw [minU_toNat]
          exact Nat.min_le_left _ _
        have hSubFee := u64_sub_toNat hff
        have hSubCap := u64_sub_toNat C
        change _ + _ + _ = _ + _ + ((Dex.read sFeeIn (b.dataPtr 0)).totalCapital - liqFee).toNat
        rw [hSubCap]
        omega,
      Or.inr ⟨hPos, rfl, b.key_ne (by decide) (hnd 3) (hnd 5), vBal, (b.acct 3).splAmount.toNat, hvBal,
        fun s hs => by
          obtain ⟨a, ha, -, hAmt⟩ := (hR.splRel _ _).mp hs
          exact (Option.some.inj (ha.symm.trans (token_slot_present z3))) ▸ hAmt.symm,
        hvAmt ▸ funded, noOv, rfl, fun {sPost ds} tail ds37 => by
          have hdr253 {i : Fin 7} (hz : (b.acct i).data.size = 165) (cT : i.val ∉ ds) :
              AccMemUnchanged sPost sFee (b.slotPtr i.val) 253 := fun _ hx =>
            mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl) (Nat.lt_of_lt_of_le i.isLt b.hLen)
              (b.hNonDup i (hnd i)) nofun (Or.inl cT) (hz ▸ (by decide : 253 ≤ 88 + 165)) hx
          obtain ⟨_, a5', h5Lk, h5Init, _, _, _, h5Am⟩ := spl_slot_readback (hnd 5) frameD
            (hdr253 z5 fun h => absurd (ds37 5 h) (by omega)) (by decide) z5 (wr hSW) ownsSrc
            tpost.srcLen tpost.srcOwner tpost.srcState
          obtain ⟨rI3, a3', h3Lk, h3Init, h3Mint, h3Own, h3Del, h3Am⟩ := spl_slot_readback (hnd 3) frameD
            (hdr253 z3 fun h => absurd (ds37 3 h) (by omega)) (by decide) z3 (wr hDW) ownsDst
            tpost.dstLen tpost.dstOwner tpost.dstState
          have h3PreM : readPubkey sD (b.dataPtr 3) = (b.acct 3).splMint := by
            have h := congrArg VaultTokenFields.mint rI3
            change readPubkey sD (b.dataPtr 3 + VaultTokenFields.mintOff) =
              byteArrayReadPubkey (b.acct 3).data VaultTokenFields.mintOff.toNat at h
            rw [show VaultTokenFields.mintOff = 0 from rfl, u64_add_0] at h
            exact h
          have h3PreW : splOwner sD (b.slotPtr 3) = (b.acct 3).splOwner := by
            have h := congrArg VaultTokenFields.wallet rI3
            change readPubkey sD (b.dataPtr 3 + VaultTokenFields.walletOff) =
              byteArrayReadPubkey (b.acct 3).data VaultTokenFields.walletOff.toNat at h
            rw [show VaultTokenFields.walletOff = 32 from rfl, show VaultTokenFields.walletOff.toNat = 32 from rfl] at h
            exact h
          have h3PreD : sD.readU32 (b.dataPtr 3 + 72) = (b.acct 3).splDelegateOpt := by
            have h := congrArg VaultTokenFields.delegateOpt rI3
            change sD.readU32 (b.dataPtr 3 + VaultTokenFields.delegateOptOff) =
              byteArrayReadU32 (b.acct 3).data VaultTokenFields.delegateOptOff.toNat at h
            rw [show VaultTokenFields.delegateOptOff = 72 from rfl,
              show VaultTokenFields.delegateOptOff.toNat = 72 from rfl] at h
            exact h
          exact ⟨token_slot_present z5, z5, token_slot_present z3, z3,
            ⟨a5', h5Lk, h5Init, by rw [h5Am, debit, MathAuto.toNat_sub_eq funded, hvAmt]⟩,
            ⟨a3', h3Lk, h3Init, h3Mint.trans (tpost.dstMint.trans (md.symm.trans h3PreM)),
              h3Own.trans (tpost.dstOwnerKept.trans h3PreW),
              h3Del.trans (tpost.dstDelegate.trans h3PreD),
              by rw [h3Am, credit, MathAuto.toNat_add_eq noOv]⟩⟩⟩⟩

end Percolator.Verify.AbstractCoreLiqFee
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreLiqFee."
